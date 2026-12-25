module

public import ArbitraryMonodromy.Frobenius

@[expose] public section

/-! The maximal common division and the induction of §4. -/

namespace Monodromy

section Division
variable {R ι : Type*} [CommRing R] {K : Ideal R} {h : R} {q : ℕ} {V : ι → R}

/-- The entries of V do not all vanish in R/K. -/
def Survives (K : Ideal R) (V : ι → R) : Prop := ∃ i, V i ∉ K

/-- A maximal exponent has a useful universal property. Every choice of quotient
column for this exponent must survive modulo h. -/
lemma maximal_division (hnil : h ^ q ∈ K) (hnz : Survives K V) :
    ∃ ν : ℕ, ν < q ∧ (∃ W : ι → R, ∀ i, V i - h ^ ν * W i ∈ K) ∧
      ∀ W : ι → R, (∀ i, V i - h ^ ν * W i ∈ K) → Survives (cut K h) W := by
  classical
  let P (n : ℕ) := ∃ W : ι → R, ∀ i, V i - h ^ n * W i ∈ K
  let ν := Nat.findGreatest P q
  have h0 : P 0 := ⟨V, by simp⟩
  have hν : P ν := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hle : ν ≤ q := Nat.findGreatest_le _
  have hlt : ν < q := by
    refine lt_of_le_of_ne hle fun e => ?_
    obtain ⟨W, hW⟩ := hν
    obtain ⟨i, hi⟩ := hnz
    apply hi
    have hh := hW i
    rw [e] at hh
    simpa using K.add_mem hh (K.mul_mem_right (W i) hnil)
  refine ⟨ν, hlt, hν, ?_⟩
  intro W hW
  by_contra hf
  unfold Survives at hf
  push Not at hf
  choose Z hZ using fun i => cut_iff.mp (hf i)
  have hn : P (ν + 1) := by
    refine ⟨Z, fun i => ?_⟩
    rw [pow_succ]
    convert K.add_mem (hW i) (K.mul_mem_left (h ^ ν) (hZ i)) using 1
    ring
  exact Nat.not_succ_le_self ν (Nat.le_findGreatest hlt hn)

end Division

open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {ρ d : ℤ} {q : ℕ} {K J : Ideal (MvPolynomial ι k)}
    {h : MvPolynomial ι k} {V : ι → MvPolynomial ι k}

/-- Homogeneous maximal division. At exponent zero choose exactly V. -/
lemma divide (hK : GradedIdeal w K) (hh : IsWeightedHomogeneous w h d)
    (hnil : h ^ q ∈ K) (hnz : Survives K V)
    (hV : ∀ i, IsWeightedHomogeneous w (V i) (q * w i - ρ)) :
    ∃ (ν : ℕ) (W : ι → S), ν < q ∧ (∀ i, V i - h ^ ν * W i ∈ K) ∧
      (∀ i, IsWeightedHomogeneous w (W i) (q * w i - (ρ + ν * d))) ∧
      (ν = 0 → W = V) ∧ Survives (cut K h) W := by
  obtain ⟨ν, hlt, ⟨A, hA⟩, hmax⟩ := maximal_division hnil hnz
  by_cases e : ν = 0
  · subst ν
    exact ⟨0, V, hlt, by simp, by simpa using hV, fun _ => rfl, hmax V (by simp)⟩
  let W (i : ι) := component w (q * w i - (ρ + ν * d)) (A i)
  have he : ∀ i, V i - h ^ ν * W i ∈ K := by
    intro i
    have hi := hK (hA i) (q * w i - ρ)
    rw [map_sub, component_mul (hh.pow ν), nsmul_eq_mul, sub_sub] at hi
    change weightedHomogeneousComponent w _ (V i) - _ ∈ K at hi
    rwa [(hV i).weightedHomogeneousComponent_same] at hi
  exact ⟨ν, W, hlt, he, fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _,
    fun h => (e h).elim, hmax W he⟩

lemma cut_thick_cons (J : Ideal S) (h : S) (fs : List S) (hq : 0 < q) :
    cut (thick J (h :: fs) q) h = thick (cut J h) fs q := by
  rw [thick_cons, thick_cut, cut_comm]
  apply le_antisymm
  · exact sup_le ((Ideal.span_le.trans Set.singleton_subset_iff).mpr
      ((cut (thick J fs q) h).pow_mem_of_mem (mem_cut _ _) _ hq)) le_rfl
  · exact le_cut _ _

/-- Strict variable support, stated just for the nonzero partial derivatives. -/
def Below (w : ι → ℤ) (d : ℤ) (a : S) : Prop :=
  ∀ i, pderiv i a ≠ 0 → w i < d

variable [Fintype ι]

/-- §3, Lemma 4, in terms of ideals of S. J is the prefix ideal and G, G' are
the two consecutive lists of radical generators. -/
def BranchStep (q : ℕ) (J : Ideal S) (h : S) (G G' : Set S) : Prop :=
  ∀ W : ι → S, row q h W ∈ J → (∀ a ∈ G, row q a W ∈ J) →
    ∀ b ∈ G', row q b W ∈ cut J h

/-- All the invariants (2)–(4) of §4, in polynomial representatives. -/
structure Column (w : ι → ℤ) (q : ℕ) (Y : ι → S) (J : Ideal S) (fs : List S)
    (G : Set S) (ρ : ℤ) (V : ι → S) : Prop where
  nonneg : 0 ≤ ρ
  degree : ∀ i, IsWeightedHomogeneous w (V i) (q * w i - ρ)
  survives : Survives (thick J fs q) V
  weak : ∀ f ∈ fs, row q f V ∈ thick J fs q
  strong : ∀ a ∈ G, row q a V ∈ J
  keep : ρ = 0 → ∀ i, V i = Y i ^ q

variable {fs : List (MvPolynomial ι k)} {Y : ι → MvPolynomial ι k}
    {G G' : Set (MvPolynomial ι k)}

/-- The key equality in §4. For zero shift we use the *ordered* equation, as the
degree comparison used for strictly positive shift would give only equality. -/
lemma Column.key (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hfs : ∀ a ∈ h :: fs, ∃ e, d ≤ e ∧ IsWeightedHomogeneous w a e)
    (hh : IsWeightedHomogeneous w h d)
    (v : Column w q Y J (h :: fs) G ρ V)
    (ordered : row q h (fun i => Y i ^ q) ∈ J) : row q h V ∈ J := by
  rcases v.nonneg.eq_or_lt with e | e
  · rwa [funext (v.keep e.symm)]
  · exact low_mem hw hJ hfs (sub_lt_self _ e) (row_degree hh v.degree)
      (v.weak h (by simp))

/-- One step, including the transfer of both systems of equations. Only the weak
equations for the remaining tail are stored. -/
theorem Column.advance (hw : ∀ i, 0 < w i) (hq : 0 < q)
    (hJ : GradedIdeal w J) (reg : RegularTail J (h :: fs))
    (hd : 0 < d) (hh : IsWeightedHomogeneous w h d)
    (hfs : ∀ a ∈ fs, ∃ e, d ≤ e ∧ IsWeightedHomogeneous w a e)
    (supportH : Below w d h) (supportG : ∀ a ∈ G, Below w d a)
    (ordered : row q h (fun i => Y i ^ q) ∈ J)
    (branch : BranchStep q J h G G')
    (v : Column w q Y J (h :: fs) G ρ V) :
    ∃ ρ' W, Column w q Y (cut J h) fs G' ρ' W := by
  have hall : ∀ a ∈ h :: fs, ∃ e, d ≤ e ∧ IsWeightedHomogeneous w a e := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨d, le_rfl, hh⟩, hfs⟩
  have hK := hJ.thick (fs := h :: fs) (fun a ha =>
    let ⟨e, _, he⟩ := hall a ha
    ⟨e, he⟩) q
  have hnil : h ^ q ∈ thick J (h :: fs) q := by rw [thick_cons]; exact mem_cut _ _
  obtain ⟨ν, W, hlt, he, hW, hzero, hnz⟩ := divide hK hh hnil v.survives v.degree
  rw [cut_thick_cons _ _ _ hq] at hnz
  obtain ⟨hr, ht⟩ := reg
  have hνd : 0 ≤ (ν : ℤ) * d := mul_nonneg (by omega) hd.le
  refine ⟨ρ + ν * d, W, add_nonneg v.nonneg hνd, hW, hnz, ?_, ?_, ?_⟩
  · intro f hf
    have hc := row_congr (f := f) hq (fun i _ => he i)
    have hm := (thick J (h :: fs) q).sub_mem (v.weak f (List.mem_cons_of_mem _ hf)) hc
    rw [sub_sub_cancel, thick_cons] at hm
    rw [thick_cut]
    exact (RegularTail.move hr (ht.powers q)).cancel_truncated hlt hm
  · have transfer (a : S) (ha : Below w d a) (hv : row q a V ∈ J) : row q a W ∈ J := by
      apply hr.pow ν
      have corr : row q a V - h ^ ν * row q a W ∈ J := by
        apply row_congr hq
        intro i hi
        have hdeg : IsWeightedHomogeneous w (h ^ ν * W i) (q * w i - ρ) := by
          convert (hh.pow ν).mul (hW i) using 1
          rw [nsmul_eq_mul]
          ring
        apply low_mem hw hJ hall _ ((v.degree i).sub hdeg) (he i)
        exact lt_of_le_of_lt (sub_le_self _ v.nonneg)
          (mul_lt_mul_of_pos_left (ha i hi) (by omega))
      simpa only [sub_sub_cancel] using J.sub_mem hv corr
    exact branch W (transfer h supportH (v.key hw hJ hall hh ordered))
      (fun a ha => transfer a (supportG a ha) (v.strong a ha))
  · intro hz
    have hρ := v.nonneg
    have eq : ν = 0 := by
      by_contra hn
      have : 0 < (ν : ℤ) * d := mul_pos (by omega) hd
      omega
    rw [hzero eq]
    exact v.keep (by omega)

end Monodromy
