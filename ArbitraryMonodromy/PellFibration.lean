module

public import ArbitraryMonodromy.PellTransport
public import ArbitraryMonodromy.CircleLift
public import ArbitraryMonodromy.SingularHistoryEquiv

@[expose] public section

/-! The mapping-torus calculation for a realization of the Pell matrix. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems Fib CategoryTheory
universe v w
variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    {Z : Type} [TopologicalSpace Z]

namespace PellExample
open MappingTorus

variable (f : ContinuousMap.HomotopyEquiv Z Z)

abbrev projection := proj (shift f.toFun)

/-- Given the graded algebra computation and the action in degree two
for a self-equivalence, the mapping torus of the shift on histories is
a fibration with infinite cohomological monodromy and collapse for every
local system. The fibre is homotopy equivalent to the original space. -/
theorem mapping_torus (R : Realization f.toFun) :
    DiskLifting (projection f) ∧
    Nonempty (ContinuousMap.HomotopyEquiv (fibre (projection f) 0) Z) ∧
    ((serre (shift f.toFun)).condition ℚ).InfiniteImage 0 2 ∧
    Pages.Collapse (sequence ℚ (projection f)).obj := by
  have := Circle.connected
  refine ⟨disk _,⟨realizeEquiv f⟩,?_,?_⟩
  · apply Fib.Condition.infinite_of_powers _ _ _ (loop (-1))
    exact infinite R (realizeEquiv f) _ (realizeHistory f)
  · apply (disk (shift f.toFun)).homotopy_collapse 0 (realizeEquiv f) R.model
      (.inl inferInstance)
    · rw [R.grades]
      exact Pell.Cup.weighted
    · rw [R.grades]
      exact Pell.Cup.even

end PellExample

end Monodromy.Singular
