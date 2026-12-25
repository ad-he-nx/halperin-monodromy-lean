module

public import ArbitraryMonodromy.DescendSphereClasses
public import ArbitraryMonodromy.DescendRationalGenerators
public import ArbitraryMonodromy.SingularTruncatedExamples
public import ArbitraryMonodromy.SingularHopfForms

@[expose] public section

/-! The first rational homotopy group of a sphere in the cubical model. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Hurewicz Singular.Sphere DGA Module

variable (n : ℕ)

theorem sphere_simple : SimplyConnectedSpace (S n) := simply_connected n (sphere_dimension n)

attribute [local instance] sphere_simple

theorem sphere_below : RationalBelow (pt n) n :=
  (rational_iff (pt n) n).mpr fun i hi => sphere_low n _ (by omega) (by omega)

theorem sphere_group :
    FiniteDimensional ℚ (rationalGroup (pt n) n) ∧ finrank ℚ (rationalGroup (pt n) n) = 1 := by
  have he := (orientation n).finrank_eq.trans (finrank_self ℚ)
  exact ⟨(rational_finite (pt n) n (sphere_below n)).mp (orientation n).symm.finiteDimensional,
    (rational_rank (pt n) n (sphere_below n)).symm.trans he⟩

theorem sphere_generator :
    FiniteDimensional ℚ ((minimalForms (S n)).Q (n+2)) ∧
      finrank ℚ ((minimalForms (S n)).Q (n+2)) = 1 := by
  have := (sphere_group n).1
  let e := rational_generators (pt n) n (Minimal.limit_minimal _) (minimalH _) (sphere_below n)
  exact ⟨e.symm.finiteDimensional,
    e.finrank_eq.trans (Subspace.dual_finrank_eq.trans (sphere_group n).2)⟩

end Monodromy.PL.Hopf
