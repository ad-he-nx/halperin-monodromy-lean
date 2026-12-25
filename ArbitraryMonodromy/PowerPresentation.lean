module

public import ArbitraryMonodromy.Box
public import ArbitraryMonodromy.Rational

@[expose] public section

/-! Regularity, a sorted presentation and equivariant retractions over
finite fields for products of truncated polynomial algebras. -/

noncomputable section
namespace Monodromy.Powers
open MvPolynomial Module Transfer CategoryTheory
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {n : ι → ℕ} {w : ι → ℤ} {s : ℤ}

def equations (k : Type*) [Field k] (n : ι → ℕ) (l : List ι) : List (MvPolynomial ι k) :=
  l.map fun i => X i ^ n i

lemma ideal_eq (k : Type*) [Field k] (n : ι → ℕ) {l : List ι} (all : ∀ i, i ∈ l) :
    Ideal.ofList (equations k n l) = ideal k n := by
  unfold ideal Ideal.ofList
  congr 1
  ext x
  simp [equations, all]

lemma mem_partial {l : List ι} {f : S} :
    f ∈ Ideal.ofList (equations k n l) ↔ ∀ m ∈ f.support, ∃ i ∈ l, n i ≤ m i := by
  have H : Ideal.ofList (equations k n l) = Ideal.span
      ((fun a => monomial a (1 : k)) '' ((fun i => Finsupp.single i (n i)) '' {i | i ∈ l})) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp [equations, X_pow_eq_monomial]
  rw [H, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

lemma regular (k : Type*) [Field k] (n : ι → ℕ) {l : List ι} (nodup : l.Nodup) :
    RegularTail ⊥ (equations k n l) := by
  suffices ∀ xs ys, l = xs ++ ys →
      RegularTail (Ideal.ofList (equations k n xs)) (equations k n ys) by
    simpa [equations] using this [] l rfl
  intro xs ys
  induction ys generalizing xs with
  | nil => intro _; trivial
  | cons i ys ih =>
    intro he
    constructor
    · apply RegularMod.pow
      intro z hz
      apply mem_partial.mpr
      intro m hm
      obtain ⟨j, hj, hj'⟩ := mem_partial.mp hz (Finsupp.single i 1 + m) (by
        rw [mem_support_iff]
        change (monomial (Finsupp.single i 1) 1 * z).coeff _ ≠ 0
        rw [coeff_monomial_mul, one_mul]
        exact mem_support_iff.mp hm)
      rw [he, List.nodup_append] at nodup
      rw [add_apply, Finsupp.single_eq_of_ne (nodup.2.2 _ hj i (by simp)), zero_add] at hj'
      exact ⟨j, hj, hj'⟩
    · simpa only [equations, List.map_append, List.map_singleton, append_eq_cut] using
        ih (xs ++ [i]) (by simp [he])

variable [Fintype ι]

theorem presentation (k : Type*) [Field k] (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i) :
    ∃ l : List ι, (∀ i, i ∈ l) ∧ (equations k n l).length = Fintype.card ι ∧
      Presentation w (ideal k n) (equations k n l) := by
  let d := fun i => n i • w i
  let cmp := fun a b => decide (d a ≤ d b)
  let xs := (Finset.univ : Finset ι).toList
  let l := xs.mergeSort cmp
  have perm : l.Perm xs := List.mergeSort_perm _ _
  have all : ∀ i, i ∈ l := fun i => perm.mem_iff.mpr (by simp [xs])
  have pair : l.Pairwise (fun i j => d i ≤ d j) := by
    have H := List.pairwise_mergeSort (le := cmp)
      (by simp only [cmp, decide_eq_true_eq]; exact fun a b c => le_trans)
      (by simp [cmp, le_total]) xs
    simpa [cmp] using H
  have hom (i : ι) : IsWeightedHomogeneous w ((X i : MvPolynomial ι k) ^ n i) (d i) :=
    (isWeightedHomogeneous_X _ _ _).pow _
  have wt' (i : ι) := wt_eq (pow_ne_zero _ (X_ne_zero _)) (hom i)
  have pos (i : ι) : 0 < d i := by
    rw [show d i = n i • w i from rfl, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (hn i))) (hw i)
  refine ⟨l, all, by simp [equations, perm.length_eq, xs], ⟨hw,
    proper _ (fun i => (hn i).trans' Nat.zero_lt_one), minimal _ hn, ideal_eq _ _ all, ?_,
    (regular k n (perm.symm.nodup (Finset.nodup_toList _))).weak⟩⟩
  constructor
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [wt']
    exact hom _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [wt']
    exact pos _
  · rw [equations, List.pairwise_map]
    simpa only [wt'] using pair

theorem finite_split [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i)
    (bound : ∏ i, n i < p) (hs : 0 < s) : Nonempty (Splitting (piece w (ideal k n)) s) := by
  obtain ⟨l, _, len, P⟩ := presentation k hw hn
  have nz (i : ι) : (n i : k) ≠ 0 := by
    have hi : n i ≤ ∏ i, n i := Finset.single_le_prod (fun j _ => (hn j).le) (Finset.mem_univ _)
    exact fun e => Nat.not_dvd_of_pos_of_lt (lt_trans Nat.zero_lt_one (hn i))
      (hi.trans_lt bound) ((CharP.cast_eq_zero_iff k p _).mp e)
  have := finite_dimensional k n
  have : Nontrivial (S ⧸ ideal k n) := Ideal.Quotient.nontrivial_iff.mpr P.proper
  let M := action (piece w (ideal k n))
  have := M.finite_image
  have dim : finrank k (S ⧸ ideal k n) < p := by rwa [dimension]
  have hc : (Nat.card (group (piece w (ideal k n)) ⧸ M.kernel) : k) ≠ 0 := by
    apply M.image_order p dim (P.dimension_duality len)
    exact fun _ nil h => nilpotent hw nz nil h
  apply of_split
  apply M.split_image s hc
  apply M.defect_injective
  exact fun _ h => negative hw nz hs h

end Monodromy.Powers
