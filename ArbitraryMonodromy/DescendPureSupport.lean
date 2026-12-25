module

public import ArbitraryMonodromy.Hilbert
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

/-! A finite-dimensional grading has finite support. Domination by
its dimensions forces the polynomial quotient to be finite and every
positive-weight coordinate to be nilpotent. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
variable {ι k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : ℤ → Submodule k A} {w : ι → ℤ}
local notation "S" => MvPolynomial ι k
variable {I : Ideal (MvPolynomial ι k)}


theorem finite_support (V : ℤ → Submodule k A) [GradedAlgebra V] [FiniteDimensional k A] :
    (Function.support (fun d => finrank k (V d))).Finite := by
  apply (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (DirectSum.Decomposition.isInternal V).submodule_iSupIndep).subset
  intro d h
  exact fun e => h (Submodule.finrank_eq_zero.mpr e)

lemma pieces_span (w : ι → ℤ) (I : Ideal S) : ⨆ i, piece w I i = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← sum_weightedHomogeneousComponent w f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f),map_sum]
  exact Submodule.sum_mem _ (fun i _ => (le_iSup (piece w I) i)
    (mem_piece.mpr ⟨_,weightedHomogeneousComponent_isWeightedHomogeneous _ _,rfl⟩))

variable [Finite ι] [GradedAlgebra V] [FiniteDimensional k A]

omit [GradedAlgebra V] [FiniteDimensional k A] in
lemma dim_zero (hw : ∀ i, 0 < w i) (hd : ∀ d, Hilbert.dim w I d ≤ finrank k (V d))
    {d : ℤ} (hz : finrank k (V d) = 0) : piece w I d = ⊥ := by
  have := Hilbert.finite_piece hw I d
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((hd d).trans_eq hz))

theorem finite_quotient (hw : ∀ i, 0 < w i) (hd : ∀ d, Hilbert.dim w I d ≤ finrank k (V d)) :
    FiniteDimensional k (S ⧸ I) := by
  let T := Function.support (fun d => finrank k (V d))
  have : Finite T := (finite_support V).to_subtype
  have E : (⨆ i : T, piece w I i.val) = ⊤ := by
    refine top_unique ((pieces_span w I).symm.le.trans (iSup_le (fun i => ?_)))
    by_cases h : i ∈ T
    · exact le_iSup (fun i : T => piece w I i.val) ⟨i,h⟩
    · rw [dim_zero hw hd (not_ne_iff.mp h)]
      exact bot_le
  apply Module.Finite.of_fg_top
  rw [← E]
  exact Submodule.fg_iSup _ fun i => Module.Finite.iff_fg.mp (Hilbert.finite_piece hw I i.val)

theorem powers (hw : ∀ i, 0 < w i) (hd : ∀ d, Hilbert.dim w I d ≤ finrank k (V d)) :
    ∃ n : ι → ℕ, ∀ i, X i ^ n i ∈ I := by
  obtain ⟨b,hb⟩ := (finite_support V).bddAbove
  refine ⟨fun _ => b.toNat+1, fun i => ?_⟩
  let m := b.toNat+1
  have lt : b < m • w i := by
    rw [nsmul_eq_mul]
    have h : (m : ℤ) ≤ m * w i := le_mul_of_one_le_right (Int.natCast_nonneg _) (hw i)
    unfold m at *
    omega
  have hz : finrank k (V (m • w i)) = 0 := by
    by_contra hn
    exact (not_le_of_gt lt) (hb hn)
  have he := dim_zero hw hd hz
  have hh : Ideal.Quotient.mk I (X i ^ m) ∈ piece w I (m • w i) :=
    mem_piece.mpr ⟨_,(isWeightedHomogeneous_X k w i).pow m,rfl⟩
  rw [he,Submodule.mem_bot,Ideal.Quotient.eq_zero_iff_mem] at hh
  exact hh

end Monodromy.Pure
