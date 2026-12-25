module

public import ArbitraryMonodromy.RawData
public import ArbitraryMonodromy.SullivanCollapse
public import ArbitraryMonodromy.SingularGeneratorIndex
public import ArbitraryMonodromy.ClosedFormality

@[expose] public section

/-! The positive-Euler conclusion for the canonical minimal model, with the topological comparison supplied in RationalTopological. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular Singular.Fib Singular.Hurewicz Monodromy.Pure LocalSystems
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Finiteness of the space of generators of the canonical minimal algebra
of rational forms. No comparison, product, or choice of model enters this condition. -/
abbrev FiniteGenerators (Y : Type) [TopologicalSpace Y] :=
  Finite (Minimal.Index (rationalForms Y))

def BettiFinite (Y : Type) [TopologicalSpace Y] : Prop :=
  (Function.support (numbers ℚ Y)).Finite

/-- Rational ellipticity, using Mathlib homotopy groups in degrees 2 and up.
The degree-one homotopy group vanishes under the simple connectivity hypothesis. -/
structure RationallyElliptic (y : Y) : Prop where
  homotopy (i : ℕ) : FiniteDimensional ℚ (rationalGroup y i)
  bounded : (Function.support (fun i => Module.finrank ℚ (rationalGroup y i))).Finite
  cohomology (i : ℕ) : FiniteDimensional ℚ (H ℚ Y i)
  finite : BettiFinite Y

theorem structure_of_finite_generators [SimplyConnectedSpace Y] (small : FiniteGenerators Y)
    (finite : BettiFinite Y) (pos : 0 < euler (numbers ℚ Y)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (M : Model ℚ Y R),
      WeightedCI M.grade ∧ ∀ j, Odd j → M.grade j = ⊥ := by
  let D := Raw.canonical Y
  exact ⟨_,_,_,D.presentation finite pos,D.structure_theorem finite pos⟩

theorem RationallyElliptic.generators [SimplyConnectedSpace Y] {y : Y} (ell : RationallyElliptic y)
    (iso : ∀ i, (minimalForms Y).Q (i+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup y i)) :
    FiniteGenerators Y := by
  have := ell.homotopy
  exact Minimal.finite_index_of_iso y _ iso ell.bounded

theorem formal_positive [SimplyConnectedSpace Y] (small : FiniteGenerators Y)
    (finite : BettiFinite Y) (pos : 0 < euler (numbers ℚ Y)) : Closed.Formal Y := by
  obtain ⟨R,_,_,M,ci,ev⟩ := structure_of_finite_generators small finite pos
  exact Closed.formality M ci ev

variable [PathConnectedSpace X] {π : C(Y,X)} (h : DiskLifting π) (b : X)

include h in
theorem collapse_positive [SimplyConnectedSpace (fibre π b)]
    (small : FiniteGenerators (fibre π b))
    (finite : BettiFinite (fibre π b)) (pos : 0 < euler (numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  h.positive b (Raw.canonical _) finite pos

include h in
theorem collapse_of_comparison [SimplyConnectedSpace (fibre π b)]
    (y : fibre π b) (ell : RationallyElliptic y)
    (iso : ∀ i, (minimalForms (fibre π b)).Q (i+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup y i))
    (pos : 0 < euler (numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_positive h b (ell.generators iso) ell.finite pos

end Monodromy.PL

