module

public import ArbitraryMonodromy.CylinderCone
public import ArbitraryMonodromy.StandardComparison
public import ArbitraryMonodromy.SingularDGAForms
public import ArbitraryMonodromy.DescendDGACup
public import ArbitraryMonodromy.FilteredComparisonCup

@[expose] public section

/-! A multiplicative rational cochain model for singular cohomology. -/

noncomputable section
namespace Monodromy.PL
open Singular
variable (X : Type) [TopologicalSpace X] {i j : ℕ}

/-- Rational forms obtained by recursively adjoining a polynomial cone
over the forms on the boundary of each standard simplex. -/
abbrev rationalForms := DGA.forms Cylinder.cone X

def rational (n : ℕ) : (rationalForms X).H n ≃ₗ[ℚ] H ℚ X n :=
  (Diagram.equivalence (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
    (Standard.contract ℚ) (Standard.extend ℚ) X n).trans (Standard.equivalence ℚ X n)

theorem rational_cup (x : (rationalForms X).H i) (y : (rationalForms X).H j) :
    rational X (i+j) ((rationalForms X).cup i j x y) =
      cupH (rational X i x) (rational X j y) := by
  let e := Diagram.equivalence (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
    (Standard.contract ℚ) (Standard.extend ℚ) X
  exact (congrArg (Standard.equivalence ℚ X (i+j))
    (Diagram.equivalence_cup (DGA.contract Cylinder.cone) (DGA.extend Cylinder.cone)
      (Standard.contract ℚ) (Standard.extend ℚ) X (DGA.product Cylinder.cone)
        (Standard.product ℚ) x y)).trans (Standard.equivalence_cup ℚ X (e i x) (e j y))

end Monodromy.PL

