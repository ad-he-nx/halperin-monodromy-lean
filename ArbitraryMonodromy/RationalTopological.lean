module

public import ArbitraryMonodromy.BarComparison
public import ArbitraryMonodromy.DescendDeckElliptic
public import ArbitraryMonodromy.RationalSpatial

@[expose] public section

/-! Theorem 1 for the topological definition of rational ellipticity.
The comparison is an isomorphism of vector spaces. Its proof does not
assert an identification with a particular Hopf invariant pairing. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.Hurewicz Singular.Fib Monodromy.Pure LocalSystems Module
variable {B E Y : Type} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace Y]

theorem loop_models : Deck.LoopModels := Deck.loopModels Bar.fibre_comparison

variable [SimplyConnectedSpace Y]

/-- Comparison obtained by iterating the path model on the components
of the constant loops, with the fundamental group removed at each step. -/
def rational_homotopy (y : Y) (fin : ∀ i, FiniteDimensional ℚ (H ℚ Y i)) (i : ℕ) :
    (minimalForms Y).Q (i+2) ≃ₗ[ℚ] Dual ℚ (rationalGroup y i) :=
  Deck.compare loop_models y fin i

theorem finite_rational_group (y : Y) (fin : ∀ i, FiniteDimensional ℚ (H ℚ Y i)) (i : ℕ) :
    FiniteDimensional ℚ (rationalGroup y i) :=
  Deck.homotopy_finite loop_models y fin i

theorem rational_homotopy_rank (y : Y) (fin : ∀ i, FiniteDimensional ℚ (H ℚ Y i)) (i : ℕ) :
    finrank ℚ ((minimalForms Y).Q (i+2)) = finrank ℚ (rationalGroup y i) :=
  Deck.rank loop_models y fin i

theorem elliptic_iff (y : Y) :
    RationallyElliptic y ↔ FiniteGenerators Y ∧ BettiFinite Y :=
  Deck.elliptic_iff loop_models y

theorem positive_characterization (y : Y) :
    CompleteIntersection Y ↔ RationallyElliptic y ∧ 0 < euler (numbers ℚ Y) := by
  rw [elliptic_iff, and_assoc]
  exact characterization

namespace RationallyElliptic
variable {y : Y} (ell : RationallyElliptic y)
include ell

theorem finite_generators : FiniteGenerators Y :=
  ell.of_loopModels loop_models

theorem structure_positive (pos : 0 < euler (numbers ℚ Y)) : CompleteIntersection Y :=
  (positive_iff ell.finite pos).mp ell.finite_generators

theorem formal (pos : 0 < euler (numbers ℚ Y)) : Closed.Formal Y :=
  formal_positive ell.finite_generators ell.finite pos

theorem even_iff : 0 < euler (numbers ℚ Y) ↔ ∀ i : ℕ, Odd i → Subsingleton (H ℚ Y i) :=
  positive_iff_even ell.finite_generators ell.finite

/-- In high degrees there are no indecomposables left to detect. -/
theorem sphere_test :
    ∀ᶠ i : ℕ in Filter.atTop, Nontrivial ((minimalForms Y).Q (i+2)) →
      ∃ f : C(Singular.Sphere.S i,Y), f (Singular.Sphere.pt i) = y ∧
        Hopf.operation (Hopf.sphere_low i) f ≠ 0 := by
  obtain ⟨d,hd⟩ := ell.bounded.bddAbove
  refine Filter.eventually_atTop.mpr ⟨d+1,fun i hi h => ?_⟩
  have := ell.homotopy i
  have := finite_minimal_Q Y ell.cohomology (i+2)
  have he := (finrank_pos_iff (R:=ℚ)).mpr h
  rw [rational_homotopy_rank y ell.cohomology] at he
  have := hd (show i ∈ Function.support (fun j => finrank ℚ (rationalGroup y j)) from he.ne')
  omega

end RationallyElliptic

/-- The positive-Euler conclusion of Theorem 1, for every local system
pulled back from the base. -/
theorem collapse_elliptic [PathConnectedSpace B] {π : C(E,B)} (h : DiskLifting π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (ell : RationallyElliptic y) (pos : 0 < euler (numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_positive h b ell.finite_generators ell.finite pos

end Monodromy.PL
