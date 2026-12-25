module

public import ArbitraryMonodromy.Ordered

@[expose] public section

/-! Enter the polynomial calculation from actual derivations of a quotient.
For negative shift the ordering condition follows from the grading alone. -/

namespace Monodromy
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {I : Ideal (MvPolynomial ι k)} {w : ι → ℤ}
    {Y : ι → MvPolynomial ι k} {s : ℤ}

/-- The degree d subspace of the quotient, expressed by homogeneous representatives. -/
noncomputable def piece (w : ι → ℤ) (I : Ideal S) (d : ℤ) : Submodule k (S ⧸ I) :=
  (weightedHomogeneousSubmodule k w d).map (Ideal.Quotient.mkₐ k I).toLinearMap

lemma mem_piece {a : S ⧸ I} {d : ℤ} :
    a ∈ piece w I d ↔ ∃ z, IsWeightedHomogeneous w z d ∧ Ideal.Quotient.mk I z = a :=
  Submodule.mem_map

/-- Shift −s. This includes degree zero when s = 0. -/
def HasShift (w : ι → ℤ) (s : ℤ) (D : Derivation k (S ⧸ I) (S ⧸ I)) : Prop :=
  ∀ d, ∀ a ∈ piece w I d, D a ∈ piece w I (d - s)

def Lifts (D : Derivation k (S ⧸ I) (S ⧸ I)) (Y : ι → S) : Prop :=
  ∀ i, Ideal.Quotient.mk I (Y i) = D (Ideal.Quotient.mk I (X i))

variable {D : Derivation k (MvPolynomial ι k ⧸ I) (MvPolynomial ι k ⧸ I)}

lemma HasShift.lifts (hD : HasShift w s D) :
    ∃ Y : ι → S, Lifts D Y ∧ ∀ i, IsWeightedHomogeneous w (Y i) (w i - s) := by
  choose Y hy he using fun i => mem_piece.mp
    (hD (w i) _ (mem_piece.mpr ⟨X i, isWeightedHomogeneous_X k w i, rfl⟩))
  exact ⟨Y, he, hy⟩

lemma Lifts.zero (h : Lifts D Y) (hz : ∀ i, Y i ∈ I) : D = 0 := by
  have hc : D.compAlgebraMap S = 0 := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [Derivation.compAlgebraMap_apply, Ideal.Quotient.algebraMap_eq,
      ← h i, zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hz i
  apply Derivation.ext
  intro a
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (D.compAlgebraMap S) z = 0
  rw [hc, zero_apply]

variable [Fintype ι]

lemma row_mul (Y : ι → S) (a b : S) :
    row 1 (a * b) Y = a * row 1 b Y + b * row 1 a Y := by
  simp only [row, pow_one, pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Lifts.chain (h : Lifts D Y) (a : S) :
    Ideal.Quotient.mk I (row 1 a Y) = D (Ideal.Quotient.mk I a) := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    have hc : Ideal.Quotient.mk I (C c) = algebraMap k (S ⧸ I) c :=
      Ideal.Quotient.mk_algebraMap k I c
    rw [hc, D.map_algebraMap]
    simp [row]
  | add a b ha hb =>
    have hr : row 1 (a + b) Y = row 1 a Y + row 1 b Y := by
      simp only [row, pow_one, map_add, add_mul, Finset.sum_add_distrib]
    rw [hr, map_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [row_mul, row_var (by decide : 0 < 1), map_add, map_mul, map_mul, map_mul,
      ha, h i, D.leibniz, smul_eq_mul, smul_eq_mul]

lemma Lifts.preserves (h : Lifts D Y) (a : S) (ha : a ∈ I) : row 1 a Y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, h.chain,
    Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

variable {F : List (MvPolynomial ι k)} {deg : MvPolynomial ι k → ℤ}
    {G : List (MvPolynomial ι k) → Set (MvPolynomial ι k)}

omit [Fintype ι] in
lemma Setup.graded (A : Setup w F deg G) (l : List S) (hl : ∀ a ∈ l, a ∈ F) :
    GradedIdeal w (Ideal.ofList l) := by
  have h := (graded_bot (k := k) w).thick
    (fs := l) (fun a ha => ⟨deg a, (A.degrees a (hl a ha)).2⟩) 1
  simpa [thick] using h

/-- A homogeneous vector field of negative weight preserving the ideal
automatically satisfies the triangular identities. -/
theorem Setup.ordered_of_positive (A : Setup w F deg G) (hs : 0 < s)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s))
    (pres : ∀ a ∈ F, row 1 a Y ∈ Ideal.ofList F) : Ordered F Y := by
  intro l h r e
  have hm : h ∈ F := by simp [e]
  have low : ∀ a ∈ h :: r, ∃ t, deg h ≤ t ∧ IsWeightedHomogeneous w a t := by
    intro a ha
    refine ⟨deg a, ?_, (A.degrees a (by simp [e, ha])).2⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact A.sorted l h r e a ha
  have hv : ∀ i, IsWeightedHomogeneous w (Y i) ((1 : ℕ) * w i - s) := by simpa using hy
  have hin := pres h hm
  rw [e, Ideal.ofList_append, sup_comm] at hin
  have hp := A.graded l (fun a ha => by simp [e, ha])
  have he : row 1 h Y ∈ thick (Ideal.ofList l) (h :: r) 1 := by
    simpa [thick] using hin
  exact low_mem A.positive hp low (sub_lt_self _ hs) (row_degree (A.degrees h hm).2 hv) he

/-- The weight-zero reduction applies as soon as the lifts are ordered.
It also works for strictly negative shift. -/
theorem derivation_zero_of_ordered (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    (A : Setup w F deg G) (branch : BranchFamily F G (p ^ n))
    {D : Derivation k (S ⧸ Ideal.ofList F) (S ⧸ Ideal.ofList F)}
    (lift : Lifts D Y) (ord : Ordered F Y) (hs : 0 ≤ s)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s)) :
    D = 0 :=
  lift.zero (ordered_vanish p n A branch ord hs hy)

/-- The negative part of Theorem 2 conditional on Lemma 4 and the presentation.
There is no lift or ordering hypothesis on the derivation. -/
theorem negative_derivation_zero (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    (A : Setup w F deg G) (branch : BranchFamily F G (p ^ n))
    {D : Derivation k (S ⧸ Ideal.ofList F) (S ⧸ Ideal.ofList F)}
    (hs : 0 < s) (hD : HasShift w s D) : D = 0 := by
  obtain ⟨Y, lift, hy⟩ := hD.lifts
  have ord := A.ordered_of_positive hs hy
    (fun a ha => lift.preserves a (Ideal.subset_span ha))
  exact derivation_zero_of_ordered p n A branch lift ord hs.le hy

end Monodromy
