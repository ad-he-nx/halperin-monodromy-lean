module

public import ArbitraryMonodromy.ConnectedCW
public import ArbitraryMonodromy.DescendRationalTotal
public import ArbitraryMonodromy.HomotopyModel

@[expose] public section

/-! The positive Euler clause in the manuscript's total dimension formulation.
The comparison through iterated loops also settles the earlier high-degree
sphere criteria independently of the sign of the Euler characteristic. -/

noncomputable section
namespace Monodromy
open Topology Set Singular Singular.Fib Singular.Hurewicz Module Filter
open scoped DirectSum

namespace PL
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem CompleteIntersection.along (h : CompleteIntersection Y)
    (e : ContinuousMap.HomotopyEquiv Z Y) : CompleteIntersection Z := by
  obtain ⟨A,_,_,M,c,even⟩ := h
  exact ⟨A,_,_,M.along e,by rwa [M.along_grade],by rwa [M.along_grade]⟩

namespace RationallyElliptic
variable [SimplyConnectedSpace Y] {y : Y} (ell : RationallyElliptic y)
include ell

theorem vanishing : ∀ᶠ i : ℕ in atTop,
    Subsingleton (rationalGroup y i) ∧ Subsingleton ((minimalForms Y).Q (i+2)) := by
  obtain ⟨n,h⟩ := ell.bounded.bddAbove
  filter_upwards [eventually_gt_atTop n] with i hi
  have he : finrank ℚ (rationalGroup y i) = 0 := by
    by_contra hn
    exact hi.not_ge (h (show i ∈ Function.support (fun j => finrank ℚ (rationalGroup y j)) from hn))
  have := ell.homotopy i
  have := finite_minimal_Q Y ell.cohomology (i+2)
  exact ⟨(finrank_zero_iff (R:=ℚ)).mp he,(finrank_zero_iff (R:=ℚ)).mp
    ((rational_homotopy_rank y ell.cohomology i).trans he)⟩

theorem pairing_eventually :
    ∀ᶠ i : ℕ in atTop, Function.Bijective (Hopf.pairing y i) := by
  filter_upwards [ell.vanishing] with i hi
  have h := hi.2
  have := (rational_homotopy y ell.cohomology i).surjective.subsingleton
  exact ⟨fun _ _ _ => h.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

theorem spatial : ∀ᶠ i : ℕ in atTop, Hopf.Spatial y i := by
  filter_upwards [ell.pairing_eventually] with i hi
  have := finite_minimal_Q Y ell.cohomology (i+2)
  exact (Hopf.spatial_iff_injective y i).mpr hi.1

theorem realizable : ∀ᶠ i : ℕ in atTop, Hopf.Realizable y i :=
  ell.spatial.mono fun i h => (Hopf.spatial_iff y i).mp h

end RationallyElliptic
end PL

namespace Manuscript

/-- Theorem 1, positive Euler characteristic clause. The two finite
direct sums are precisely the rational homotopy and cohomology hypotheses. -/
theorem theorem_one_positive {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [T2Space B] [ConnectedSpace B] [CWComplex (univ : Set B)] {π : C(E,B)} (h : DiskLifting π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ (fibre π b)))
    (pos : 0 < Pure.euler (Pure.numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj := by
  have := connected_cw B
  exact PL.collapse_elliptic_total h b y homotopy cohomology pos

end Manuscript
end Monodromy
