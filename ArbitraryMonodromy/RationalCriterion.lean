module

public import ArbitraryMonodromy.RationalElliptic
public import ArbitraryMonodromy.FilteredClosedGenerators
public import ArbitraryMonodromy.SingularGeneratorType
public import ArbitraryMonodromy.FilteredEulerFormula

@[expose] public section

/-! Canonical finite-model criteria and a reduction to homotopy detection. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular Singular.Fib Singular.Hurewicz Monodromy.Pure LocalSystems
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The finite-dimensionality part holds without knowing the homotopy type
of the indecomposables. Only eventual vanishing is needed in addition. -/
theorem RationallyElliptic.finite_of_detection [SimplyConnectedSpace Y] {y : Y}
    (h : RationallyElliptic y)
    (det : ∀ᶠ i : ℕ in Filter.atTop, Nontrivial ((minimalForms Y).Q (i+2)) →
      Nontrivial (rationalGroup y i)) : FiniteGenerators Y := by
  obtain ⟨d,hd⟩ := h.bounded.bddAbove
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 det
  apply finite_minimal_index Y h.cohomology (n := d+m+1)
  intro j hj
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  apply not_nontrivial_iff_subsingleton.mp
  intro hi
  have := hm i (by omega) hi
  have := h.homotopy i
  have hs : i ∈ Function.support (fun i => Module.finrank ℚ (rationalGroup y i)) :=
    (Module.finrank_pos (R := ℚ) (M := rationalGroup y i)).ne'
  have := hd hs
  omega

variable [SimplyConnectedSpace Y]

theorem Closed.HasPureModel.finite (h : Closed.HasPureModel Y) : FiniteGenerators Y := by
  obtain ⟨n,hs⟩ := h.stops
  apply Minimal.finite_index (rationalForms Y) hs
  intro i
  have := h.finite_generators i
  exact (Minimal.indecomposables _ i).finiteDimensional

def CompleteIntersection (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (M : Model ℚ Y R),
      WeightedCI M.grade ∧ ∀ j, Odd j → M.grade j = ⊥

omit [SimplyConnectedSpace Y] in
lemma CompleteIntersection.pure (h : CompleteIntersection Y) : Closed.HasPureModel Y := by
  obtain ⟨_,_,_,M,c,e⟩ := h
  exact Closed.pure_model M c e

/-- At positive Euler characteristic, the finite minimal model criterion
is equivalent to the even complete-intersection condition. -/
theorem positive_iff (finite : BettiFinite Y) (pos : 0 < euler (numbers ℚ Y)) :
    FiniteGenerators Y ↔ CompleteIntersection Y :=
  ⟨fun h => structure_of_finite_generators h finite pos,fun c => c.pure.finite⟩

theorem positive_iff_even (small : FiniteGenerators Y) (finite : BettiFinite Y) :
    0 < euler (numbers ℚ Y) ↔ ∀ i : ℕ, Odd i → Subsingleton (H ℚ Y i) :=
  (Raw.canonical Y).positive_iff_even finite

omit [SimplyConnectedSpace Y] in
theorem collapse_of_detection [PathConnectedSpace X] {π : C(Y,X)}
    (h : DiskLifting π) (b : X) [SimplyConnectedSpace (fibre π b)]
    (y : fibre π b) (ell : RationallyElliptic y)
    (det : ∀ᶠ i : ℕ in Filter.atTop,
      Nontrivial ((minimalForms (fibre π b)).Q (i+2)) → Nontrivial (rationalGroup y i))
    (pos : 0 < euler (numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_positive h b (ell.finite_of_detection det) ell.finite pos

end Monodromy.PL

