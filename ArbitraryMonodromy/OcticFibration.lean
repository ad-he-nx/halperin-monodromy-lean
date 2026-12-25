module

public import ArbitraryMonodromy.PellHomeomorphism
public import ArbitraryMonodromy.OcticRealization

@[expose] public section

/-! An end-to-end realization of the section 6 rational calculations by a mapping torus. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

open MappingTorus

abbrev projection := proj pell
abbrev fibreModel := PellExample.presentation pell realization

theorem computed_action (u : H ℚ (fibre projection 0) 2) :
    fibreModel.embed 2 (((disk pell).serre.condition ℚ).move (loop (-1)) 2 u) =
      Cup.monodromy.rep Pell.gen (fibreModel.embed 2 u) :=
  PellExample.action pell realization u

lemma simple_fibre : SimplyConnectedSpace (fibre projection 0) := by
  have := Octic.simple
  exact (identify pell).symm.toHomotopyEquiv.simplyConnectedSpace

/-- A simply connected rational realization of the example in §6, with
the specified complete intersection, infinite order on H² and collapse
for every coefficient system. -/
theorem example_pell :
    DiskLifting projection ∧ SimplyConnectedSpace (fibre projection 0) ∧
    fibreModel.grade = Cup.monodromy.grade ∧ WeightedCI fibreModel.grade ∧
    (∀ i, Odd i → fibreModel.grade i = ⊥) ∧
    ((disk pell).serre.condition ℚ).InfiniteImage 0 2 ∧
    Pages.Collapse (sequence ℚ projection).obj := by
  have eq := PellExample.grades pell realization
  change fibreModel.grade = Cup.monodromy.grade at eq
  rw [eq]
  exact ⟨disk _,simple_fibre,rfl,Cup.weighted,Cup.even,
    PellExample.infinite_image _ realization,PellExample.collapse _ realization⟩

end Monodromy.Singular.Octic.Forms

