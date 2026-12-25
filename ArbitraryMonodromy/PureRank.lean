module

public import ArbitraryMonodromy.PureBetti

@[expose] public section

/-! Finite-dimensionality and the Euler calculation at a single exterior degree and weight. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

def botPiece (w : ι → ℤ) (k : Type u) [Field k] (n : ℤ) :
    weightedHomogeneousSubmodule k w n ≃ₗ[k] piece w (⊥ : Ideal (MvPolynomial ι k)) n :=
  Submodule.equivMapOfInjective (Ideal.Quotient.mkₐ k (⊥ : Ideal (MvPolynomial ι k))).toLinearMap
    (by
      intro x y he
      exact sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp he))) _

variable [Fintype ι]

theorem finite_part (hw : ∀ i, 0<w i) (F : Seq) (i n : ℤ) :
    FiniteDimensional k (part w F i n) := by
  induction F generalizing i n with
  | nil =>
    by_cases h : i = 0
    · erw [part,ite_eq_left h]
      have := Hilbert.finite_piece hw (⊥ : Ideal S) n
      exact (botPiece w k n).symm.finiteDimensional
    · erw [part,ite_eq_right h]
      infer_instance
  | cons f F ih =>
    have := ih i n
    have := ih (i-1) (n-f.2)
    exact (Submodule.prodEquiv _ _).symm.finiteDimensional

theorem rank_nil (k : Type u) [Field k] (hw : ∀ i, 0<w i) (i n : ℤ) :
    rank w ([] : List (MvPolynomial ι k × ℤ)) i n =
      if i = 0 then Hilbert.dim w (⊥ : Ideal (MvPolynomial ι k)) n else 0 := by
  have := Hilbert.finite_piece hw (⊥ : Ideal (MvPolynomial ι k)) n
  by_cases h : i = 0
  · rw [ite_eq_left h,rank]
    erw [part,ite_eq_left h]
    exact (botPiece w k n).finrank_eq
  · rw [ite_eq_right h,rank_outside (by simp; omega)]

theorem rank_cons (hw : ∀ i, 0<w i) (f : S × ℤ) (F : Seq) (i n : ℤ) :
    rank w (f::F) i n = rank w F i n + rank w F (i-1) (n-f.2) := by
  have := finite_part hw F i n
  have := finite_part hw F (i-1) (n-f.2)
  exact (Submodule.prodEquiv (part w F i n) (part w F (i-1) (n-f.2))).finrank_eq.trans
    finrank_prod

omit [Fintype ι] in
lemma split_rank {U : Type*} [AddCommGroup U] [Module k U] (P : Submodule k U)
    [FiniteDimensional k P] (D : U →ₗ[k] U) :
    finrank k (P.map D) + finrank k (P ⊓ LinearMap.ker D : Submodule k U) = finrank k P := by
  let f := D.comp P.subtype
  have he : LinearMap.range f = P.map D := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker f).map P.subtype = P ⊓ LinearMap.ker D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,h,rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [he,(Submodule.equivMapOfInjective _ P.subtype_injective (LinearMap.ker f)).finrank_eq,hk] at h
  exact h

theorem rank_eq (hw : ∀ i, 0<w i) (hf : Homogeneous w F) (i n : ℤ) :
    rank w F i n = betti w F i n + incoming w F i n + incoming w F (i-1) n := by
  have := finite_part hw F i n
  have : FiniteDimensional k (cycles w F i n) :=
    Submodule.finiteDimensional_of_le (show cycles w F i n ≤ part w F i n from inf_le_left)
  have he : incoming w F (i-1) n + finrank k (cycles w F i n) = rank w F i n := by
    rw [incoming,boundaries,sub_add_cancel]
    exact split_rank _ _
  have le : incoming w F i n ≤ finrank k (cycles w F i n) :=
    Submodule.finrank_mono (boundaries_le hf)
  rw [betti,Nat.sub_add_cancel le,add_comm,he]


end Monodromy.Pure
