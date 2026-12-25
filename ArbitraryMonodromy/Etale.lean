module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

@[expose] public section

/-! Extending absolute derivations along fractions and finite separable
extensions. We use the universal property of Kähler differentials. -/

namespace Monodromy.Tangent
open KaehlerDifferential
open scoped nonZeroDivisors

theorem extend {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    [Algebra.FormallyEtale R A] (d : Derivation ℤ R R) :
    ∃ E : Derivation ℤ A A, ∀ x, E (algebraMap R A x) = algebraMap R A (d x) := by
  let e := (tensorKaehlerEquivOfFormallyEtale ℤ R A).symm
  let l := (Algebra.linearMap R A).comp d.liftKaehlerDifferential
  let m := (l.liftBaseChange A).comp e.toLinearMap
  refine ⟨m.compDer (D ℤ A), fun x => ?_⟩
  change m (D ℤ A (algebraMap R A x)) = _
  simp [m, e, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, l]

theorem extend_fraction {O : Type*} [CommRing O] [IsDomain O]
    (F K : Type*) [Field F] [Field K] [Algebra O F] [IsFractionRing O F]
    [Algebra F K] [Algebra O K] [IsScalarTower O F K]
    [Algebra.IsSeparable F K] (d : Derivation ℤ O O) :
    ∃ E : Derivation ℤ K K, ∀ x, E (algebraMap O K x) = algebraMap O K (d x) := by
  have : Algebra.FormallyEtale O F := Algebra.FormallyEtale.of_isLocalization O⁰
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  obtain ⟨D, hD⟩ := extend F d
  obtain ⟨E, hE⟩ := extend K D
  exact ⟨E, fun x => by rw [IsScalarTower.algebraMap_apply O F K, hE, hD,
    IsScalarTower.algebraMap_apply O F K]⟩

end Monodromy.Tangent
