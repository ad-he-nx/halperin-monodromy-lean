module

public import ArbitraryMonodromy.SingularGeneratorDeletion
public import ArbitraryMonodromy.SingularGeneratorForms

@[expose] public section

/-! Finiteness of the homogeneous generator basis from bounds on
indecomposables or their comparison with rational homotopy. -/

noncomputable section
namespace Monodromy.PL.DGA.Minimal
variable {k : Type} [Field k] (B : DGA k) {n : ℕ}

theorem finite_index (bound : Stops B n)
    (finite : ∀ i : ℕ, FiniteDimensional k ((limit B).Q (i+2))) : Finite (Index B) := by
  have hb (i : ℕ) : Finite (BasisIndex B i) := by
    have := finite i
    have : FiniteDimensional k (generators B i).V :=
      FiniteDimensional.of_injective _ (indecomposables B i).injective
    exact (basis B i).finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 _ _)
  have he (a : Index B) : a.1 < n := by
    by_contra! h
    exact (basis B a.1).ne_zero a.2 (((stops_iff B).mp bound a.1 h).elim _ _)
  let f : Index B → Σ i : Fin n, BasisIndex B i.val := fun a => ⟨⟨a.1,he a⟩,a.2⟩
  let g : (Σ i : Fin n, BasisIndex B i.val) → Index B := fun a => ⟨a.1.val,a.2⟩
  exact Finite.of_injective f (Function.LeftInverse.injective (g := g) (fun _ => rfl))

open Singular.Hurewicz
variable {X : Type} [TopologicalSpace X] (x : X)

theorem finite_index_of_iso (B : DGA ℚ)
    (iso : ∀ i, (limit B).Q (i+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x i))
    [∀ i, FiniteDimensional ℚ (rationalGroup x i)]
    (supp : (Function.support (fun i => Module.finrank ℚ (rationalGroup x i))).Finite) :
    Finite (Index B) := by
  obtain ⟨d,hd⟩ := supp.bddAbove
  apply finite_index B (n := d+1)
  · intro j hj
    obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
    have hz : Module.finrank ℚ (rationalGroup x i) = 0 := by
      by_contra h
      have := hd (show i ∈ Function.support (fun m => Module.finrank ℚ (rationalGroup x m)) from h)
      omega
    have := (Module.finrank_zero_iff.mp hz)
    exact (iso i).injective.subsingleton
  intro i
  exact FiniteDimensional.of_injective _ (iso i).injective

end Monodromy.PL.DGA.Minimal
