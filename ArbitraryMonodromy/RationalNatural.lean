module

public import ArbitraryMonodromy.PolynomialForms
public import ArbitraryMonodromy.DescendScalarCup
public import ArbitraryMonodromy.FilteredComparisonNatural

@[expose] public section

/-! Naturality of the rational cohomology comparison and its value on the unit. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.Fib
variable (X : Type) [TopologicalSpace X] {i j : ℕ}

variable {X} {Y : Type} [TopologicalSpace Y]

theorem Standard.equivalence_natural (f : C(X,Y)) (x : (Standard.diagram ℚ).H Y i) :
    Standard.equivalence ℚ X i ((Standard.diagram ℚ).pull f i x) =
      mapH ℚ f i (Standard.equivalence ℚ Y i x) := by
  obtain ⟨a,rfl⟩ := (Standard.diagram ℚ).onto Y i x
  rfl

theorem rational_natural (f : C(X,Y)) (x : (rationalForms Y).H i) :
    rational X i ((DGA.pull Cylinder.cone f).mapH i x) = mapH ℚ f i (rational Y i x) := by
  exact (congrArg (Standard.equivalence ℚ X i)
    (Diagram.equivalence_natural (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
      (Standard.contract ℚ) (Standard.extend ℚ) f x)).trans (Standard.equivalence_natural f _)

theorem rational_unit (X : Type) [TopologicalSpace X] :
    rational X 0 ((rationalForms X).toH 0
      ⟨(rationalForms X).unit,(rationalForms X).closed⟩) = oneH ℚ X := by
  exact congrArg (Standard.equivalence ℚ X 0)
    (Diagram.equivalence_one (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
      (Standard.contract ℚ) (Standard.extend ℚ) X)

end Monodromy.PL

