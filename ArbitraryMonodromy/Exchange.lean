module

public import ArbitraryMonodromy.LocalNilpotence

@[expose] public section

/-! Regularity under graded row operations. An elementary graded separation
argument replaces localization at a maximal ideal when permuting equations. -/

namespace Monodromy

section Lists
variable {R : Type*} [CommRing R] {J : Ideal R} {x y : R} {l r : List R}

/-- Add the equations of a list to an existing ideal. -/
def joinList (J : Ideal R) (l : List R) : Ideal R := Ideal.ofList l ⊔ J

@[simp] lemma join_nil (J : Ideal R) : joinList J [] = J := by simp [joinList]

lemma join_cons (J : Ideal R) (x : R) (l : List R) :
    joinList J (x :: l) = joinList (cut J x) l := by
  simp [joinList, cut, sup_comm, sup_left_comm]

lemma join_append (J : Ideal R) (l r : List R) :
    joinList J (l ++ r) = joinList (joinList J l) r := by
  simp [joinList, sup_comm, sup_assoc]

lemma join_cut (J : Ideal R) (x : R) (l : List R) :
    joinList (cut J x) l = cut (joinList J l) x := by
  unfold joinList cut
  exact sup_left_comm ..

lemma RegularTail.append :
    RegularTail J (l ++ r) ↔ RegularTail J l ∧ RegularTail (joinList J l) r := by
  induction l generalizing J with
  | nil => simp [RegularTail]
  | cons a l ih => simp only [List.cons_append, RegularTail, ih, join_cons, and_assoc]

lemma RegularTail.weak (h : RegularTail ⊥ l) : RingTheory.Sequence.IsWeaklyRegular R l := by
  constructor
  intro i hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  change ∀ a, l[i] * a ∈ Ideal.ofList (l.take i) * ⊤ → a ∈ Ideal.ofList (l.take i) * ⊤
  rw [Ideal.mul_top]
  have hs : RegularTail ⊥ (l.take (i+1) ++ l.drop (i+1)) := by simpa
  rw [List.take_succ_eq_append_getElem hi, List.append_assoc, List.singleton_append,
    RegularTail.append, joinList, sup_bot_eq] at hs
  exact hs.2.1

lemma first_containing (hz : y ∉ J) (hy : y ∈ joinList J l) :
    ∃ a b c, l = a ++ b :: c ∧ y ∉ joinList J a ∧ y ∈ cut (joinList J a) b := by
  induction l generalizing J with
  | nil => simp [hz] at hy
  | cons b l ih =>
    by_cases h : y ∈ cut J b
    · exact ⟨[], b, l, rfl, by simpa, by simpa⟩
    rw [join_cons] at hy
    obtain ⟨a, d, c, he, hn, hm⟩ := ih h hy
    exact ⟨b :: a, d, c, by rw [he, List.cons_append], by rwa [join_cons], by rwa [join_cons]⟩

lemma replace_regular (hx : RegularMod J x) {u : R} (hu : IsUnit u)
    (hy : y - x * u ∈ J) : RegularMod J y ∧ cut J y = cut J x := by
  constructor
  · intro z hz
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hm := J.sub_mem hz (J.mul_mem_right z hy)
    have he : y * z - (y - x * u) * z = x * (u * z) := by ring
    rw [he] at hm
    have hu' := J.mul_mem_right v (hx _ hm)
    rwa [mul_right_comm, hv, one_mul] at hu'
  · apply le_antisymm
    · exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (cut_iff.mpr ⟨u, hy⟩)) (le_cut _ _)
    · apply sup_le _ (le_cut _ _)
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      refine cut_iff.mpr ⟨v, ?_⟩
      have hh := J.neg_mem (J.mul_mem_right v hy)
      rwa [sub_mul, mul_assoc x, hv, mul_one, neg_sub] at hh

end Lists

open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {J : Ideal (MvPolynomial ι k)}
    {x y : MvPolynomial ι k} {a b : ℤ} {l r : List (MvPolynomial ι k)}

lemma GradedIdeal.join (hJ : GradedIdeal w J)
    (hl : ∀ z ∈ l, ∃ d, IsWeightedHomogeneous w z d) :
    GradedIdeal w (joinList J l) := by
  simpa [Monodromy.thick, joinList] using hJ.thick hl 1

/-- Swap two consecutive equations: take components in successively thicker
quotients. This needs positive degree only for the first equation. -/
lemma RegularMod.swap (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hx : RegularMod J x) (hy : RegularMod (cut J x) y)
    (ha : 0 < a) (hm : IsWeightedHomogeneous w x a) : RegularMod J y := by
  intro z hz
  have hall (d : ℤ) : component w d z ∈ J := by
    let n := d.toNat + 1
    have hlt : d < n • a := by
      rw [nsmul_eq_mul]
      have h : d < (n : ℤ) := by unfold n; omega
      exact h.trans_le (le_mul_of_one_le_right (by omega) (by omega))
    have ht := hx.thicken hy n z (le_cut _ _ hz)
    obtain ⟨c, hc⟩ := cut_iff.mp ht
    have hu := hJ hc d
    rw [map_sub, component_mul (hm.pow n), component_neg hw (sub_neg.mpr hlt),
      mul_zero, sub_zero] at hu
    exact hu
  rw [← sum_weightedHomogeneousComponent w z,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp z)]
  exact Ideal.sum_mem _ (fun d _ => hall d)

/-- Move one equation from an arbitrary position to the front of a regular tail. -/
lemma RegularTail.front (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hl : ∀ z ∈ l, ∃ d, 0 < d ∧ IsWeightedHomogeneous w z d)
    (reg : RegularTail J (l ++ y :: r)) : RegularTail J (y :: (l ++ r)) := by
  induction l generalizing J with
  | nil => exact reg
  | cons z l ih =>
    obtain ⟨d, hd, hz⟩ := hl z (by simp)
    obtain ⟨hreg, ht⟩ := reg
    obtain ⟨hy, ht'⟩ := ih (hJ.cut hz) (fun u hu => hl u (by simp [hu])) ht
    refine ⟨hreg.swap hw hJ hy hd hz, hreg.move hy, ?_⟩
    rwa [cut_comm]

/-- At the least remaining weight the coefficient of an essential generator
must be a nonzero constant. -/
lemma pivot (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hx : IsWeightedHomogeneous w x a) (hy : IsWeightedHomogeneous w y b)
    (le : b ≤ a) (hn : y ∉ J) (hi : y ∈ cut J x) :
    ∃ u : S, IsUnit u ∧ y - x * u ∈ J := by
  obtain ⟨z, hz⟩ := cut_iff.mp hi
  have hc := hJ hz b
  rw [map_sub, component_mul hx] at hc
  change weightedHomogeneousComponent w b y - _ ∈ J at hc
  rw [hy.weightedHomogeneousComponent_same] at hc
  rcases le.eq_or_lt with he | he
  · subst b
    rw [sub_self] at hc
    have h := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) 0 z
    have eq : component w 0 z = C ((component w 0 z).coeff 0) := by
      rw [← monomial_zero']
      apply h.eq_monomial_of_unique_weight
      intro c hzero
      by_contra hn'
      exact (weight_pos hw hn').ne' hzero
    refine ⟨_, ?_, hc⟩
    rw [eq]
    apply IsUnit.map
    apply isUnit_iff_ne_zero.mpr
    intro he
    rw [he, map_zero] at eq
    exact hn (by simpa only [eq, mul_zero, sub_zero] using hc)
  · rw [component_neg hw (sub_neg.mpr he), mul_zero, sub_zero] at hc
    exact (hn hc).elim

end Monodromy
