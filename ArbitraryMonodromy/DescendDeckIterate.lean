module

public import ArbitraryMonodromy.DescendDeckInitial
public import ArbitraryMonodromy.FilteredDeckApplication

@[expose] public section

/-! From the path-space comparison to rational homotopy in all degrees.
The higher generators pass to the next simply connected cover. Once
the generator has degree two the next loop component detects it via
the usual classification of degree-one cohomology. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular.Hurewicz
variable {Y : Type} [TopologicalSpace Y]

namespace Deck

theorem loopModels (goal : Bar.FibreComparison) : LoopModels :=
  fun b hc fin => loop_model b hc fin goal

def iterate (h : LoopModels) (y : Y) (m i : ℕ) (a : Input (point y m)) :
    (Minimal.limit (forms (point y m))).Q (i+2) ≃ₗ[ℚ]
      Singular.H ℚ (Component y (m+i+1)) 1 := by
  induction i generalizing m with
  | zero => exact (step h a (componentNext y m)).first
  | succ i ih =>
    let s := step h a (componentNext y m)
    have hm := Singular.Deck.mobile_iterated y m
    rw [show m+(i+1)+1 = m+1+i+1 by omega]
    exact (s.higher hm a i).trans (ih (m+1) (s.next hm a))

variable [SimplyConnectedSpace Y] (h : LoopModels) (y : Y)
  (fin : ∀ i, FiniteDimensional ℚ (Singular.H ℚ Y i))

def compare (h : LoopModels) (y : Y)
    (fin : ∀ i, FiniteDimensional ℚ (Singular.H ℚ Y i)) (i : ℕ) :
    (minimalForms Y).Q (i+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup y i) := by
  let e := iterate h y 0 i (initialInput y fin)
  rw [Nat.zero_add] at e
  exact (initial_Q y fin _).trans
    (e.trans ((degreeOneComponent y (i+1) ℚ).trans (rationalDual y i)))

include h fin in
theorem homotopy_finite (i : ℕ) : FiniteDimensional ℚ (rationalGroup y i) := by
  have := finite_minimal_Q Y fin (i+2)
  exact (Module.finite_dual_iff ℚ).mp (compare h y fin i).finiteDimensional

include h fin in
theorem rank (i : ℕ) :
    Module.finrank ℚ ((minimalForms Y).Q (i+2)) = Module.finrank ℚ (rationalGroup y i) :=
  (compare h y fin i).finrank_eq.trans Subspace.dual_finrank_eq

end Deck

theorem RationallyElliptic.of_loopModels [SimplyConnectedSpace Y] {y : Y}
    (ell : RationallyElliptic y) (h : Deck.LoopModels) : FiniteGenerators Y :=
  ell.generators (Deck.compare h y ell.cohomology)

end Monodromy.PL
