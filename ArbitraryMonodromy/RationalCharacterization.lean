module

public import ArbitraryMonodromy.RationalCriterion
public import ArbitraryMonodromy.FilteredSectionSix
public import ArbitraryMonodromy.DescendTotalGrade

@[expose] public section

/-! The finite minimal-model characterization and its application to the mapping torus. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular Singular.Fib Singular.Hurewicz Monodromy.Pure LocalSystems
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem finite_grades {B : Type} [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    (V : ℤ → Submodule ℚ B) (h : iSupIndep V) :
    (Function.support (fun d => Module.finrank ℚ (V d))).Finite := by
  apply (WellFoundedGT.finite_ne_bot_of_iSupIndep h).subset
  intro d hd e
  exact hd (Submodule.finrank_eq_zero.mpr e)

lemma CompleteIntersection.betti (h : CompleteIntersection Y) : BettiFinite Y := by
  obtain ⟨R,_,_,M,c,_⟩ := h
  let : FiniteDimensional ℚ R := c.finite
  have hf : FiniteDimensional ℚ (Total ℚ Y) := M.equiv.symm.finiteDimensional
  apply (@finite_grades (Total ℚ Y) _ _ hf _ (grade_independent ℚ Y)).subset
  intro d hd
  cases d with
  | negSucc i => exact (hd rfl).elim
  | ofNat i =>
    have he : Module.finrank ℚ (H ℚ Y i) = Module.finrank ℚ (grade ℚ Y i) :=
      (LinearEquiv.ofInjective (single (k := ℚ) (Y := Y) i) (DirectSum.of_injective i)).finrank_eq
    exact fun e => hd (he.trans e)

lemma CompleteIntersection.odd (h : CompleteIntersection Y) (n : ℕ) (hn : Odd n) :
    Subsingleton (H ℚ Y n) := by
  obtain ⟨R,_,_,M,_,ev⟩ := h
  have hv := ev n (by exact_mod_cast hn)
  have he : Subsingleton (M.grade (n:ℤ)) := by rw [hv]; infer_instance
  exact (M.degree n).injective.subsingleton

/-- The positive-Euler description in terms of generators of rational forms. -/
theorem characterization [SimplyConnectedSpace Y] :
    CompleteIntersection Y ↔ FiniteGenerators Y ∧ BettiFinite Y ∧ 0 < euler (numbers ℚ Y) :=
  ⟨fun h => ⟨h.pure.finite,h.betti,(positive_iff_even h.pure.finite h.betti).mpr h.odd⟩,
    fun ⟨g,f,p⟩ => structure_of_finite_generators g f p⟩

open Singular.Octic Singular.Octic.Forms

/-- The algebraic ellipticity criterion holds on the actual finite CW fibre. -/
theorem SectionSix.elliptic :
    FiniteGenerators Octic.Y ∧ BettiFinite Octic.Y ∧ 0 < euler (numbers ℚ Octic.Y) := by
  have : SimplyConnectedSpace Octic.Y := simple_fibre
  exact characterization.mp ⟨_,_,_,fibreModel,example_pell.2.2.2.1,example_pell.2.2.2.2.1⟩

theorem SectionSix.apply_positive : Pages.Collapse (sequence ℚ projection).obj := by
  have : SimplyConnectedSpace Octic.Y := simple_fibre
  exact collapse_positive example_pell.1 0 SectionSix.elliptic.1 SectionSix.elliptic.2.1 SectionSix.elliptic.2.2

end Monodromy.PL

