module

public import ArbitraryMonodromy.PellFibration

@[expose] public section

/-! The actual loop action in the mapping torus of a homeomorphism realizing the Pell data. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems Fib CategoryTheory
universe v w
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    {Z : Type w} [TopologicalSpace Z]

namespace PellExample
open MappingTorus

variable {W : Type} [TopologicalSpace W] (φ : W ≃ₜ W)
    (R : Realization φ.toContinuousMap)

def presentation := R.model.along (identify φ).symm.toHomotopyEquiv

lemma grades : (presentation φ R).grade = Pell.Cup.monodromy.grade :=
  (R.model.along_grade _).trans R.grades

lemma commute (x : H ℚ W 2) :
    ((serre φ).condition ℚ).move (loop (-1)) 2
      (mapH ℚ (identify φ).symm.toContinuousMap 2 x) =
    mapH ℚ (identify φ).symm.toContinuousMap 2 (mapH ℚ φ.toContinuousMap 2 x) := by
  let L := homotopyEquiv (ModuleCat.of ℚ ℚ) (identify φ).toHomotopyEquiv 2
  have he (y : H ℚ W 2) :
      mapH ℚ (sectionZero φ) 2 (mapH ℚ (identify φ).symm.toContinuousMap 2 y) = y :=
    L.apply_symm_apply y
  apply (show Function.Injective (mapH ℚ (sectionZero φ) 2) from L.injective)
  rw [realize,he,he]

include R in
theorem infinite_image : ((serre φ).condition ℚ).InfiniteImage 0 2 := by
  apply Fib.Condition.infinite_of_powers _ _ _ (loop (-1))
  exact infinite R (identify φ).symm.toHomotopyEquiv _ (commute φ)

include R in
theorem collapse : Pages.Collapse (sequence ℚ (proj φ)).obj := by
  have := Circle.connected
  apply (disk φ).theorem_one 0 (presentation φ R)
  · rw [grades]; exact Pell.Cup.weighted
  · rw [grades]; exact Pell.Cup.even

theorem action (x : H ℚ (fibre (proj φ) 0) 2) :
    (presentation φ R).embed 2 (((serre φ).condition ℚ).move (loop (-1)) 2 x) =
    Pell.Cup.monodromy.rep Pell.gen ((presentation φ R).embed 2 x) := by
  obtain ⟨y,rfl⟩ := (homotopyEquiv (ModuleCat.of ℚ ℚ) (identify φ).symm.toHomotopyEquiv 2).surjective x
  change (presentation φ R).embed 2 (((serre φ).condition ℚ).move (loop (-1)) 2
    (mapH ℚ (identify φ).symm.toContinuousMap 2 y)) =
    Pell.Cup.monodromy.rep Pell.gen ((presentation φ R).embed 2
      (mapH ℚ (identify φ).symm.toContinuousMap 2 y))
  rw [commute]
  have h (z : H ℚ W 2) :
      (presentation φ R).embed 2 (mapH ℚ (identify φ).symm.toContinuousMap 2 z) =
        R.model.embed 2 z := R.model.along_embed (identify φ).symm.toHomotopyEquiv 2 z
  rw [h,h,R.action]

end PellExample

end Monodromy.Singular
