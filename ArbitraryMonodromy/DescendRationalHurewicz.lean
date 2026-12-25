module

public import ArbitraryMonodromy.DescendHurewicz
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! Rational homotopy groups and the first-degree comparison in dual
vector-space form. The integer tensor product kills the torsion in
the first homotopy group under consideration. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open scoped Topology TensorProduct
universe v
variable {X : Type v} [TopologicalSpace X] (x : X) (n : ℕ)

/-- Rational homotopy in degree n+2. -/
abbrev rationalGroup := ℚ ⊗[ℤ] Additive (π_ (n+2) X x)

def rationalDual :
    (Additive (π_ (n+2) X x) →+ ℚ) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (addMonoidHomLequivInt ℚ).trans (LinearMap.liftBaseChangeEquiv ℚ)

lemma rationalDual_one (φ : Additive (π_ (n+2) X x) →+ ℚ) (a : Additive (π_ (n+2) X x)) :
    rationalDual x n φ (1 ⊗ₜ[ℤ] a) = φ a :=
  LinearMap.liftBaseChange_one_tmul ℚ φ.toIntLinearMap a

variable [PathConnectedSpace X] (h : Connected x (n+1))

def rational (h : Connected x (n+1)) :
    H ℚ X (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (first x ℚ (n+1) h).trans (rationalDual x n)

include h

theorem finite_iff :
    FiniteDimensional ℚ (H ℚ X (n+2)) ↔ FiniteDimensional ℚ (rationalGroup x n) := by
  let e := rational x n h
  constructor
  · intro h'
    exact (Module.finite_dual_iff ℚ).mp (Module.Finite.of_surjective _ e.surjective)
  · intro h'
    exact Module.Finite.of_surjective _ e.symm.surjective

theorem rank_eq : Module.finrank ℚ (H ℚ X (n+2)) =
    Module.finrank ℚ (rationalGroup x n) :=
  (rational x n h).finrank_eq.trans (Subspace.dual_finrank_eq)

end Monodromy.Singular.Hurewicz
