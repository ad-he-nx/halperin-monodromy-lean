module

public import ArbitraryMonodromy.DescendFilteredAbutment
public import ArbitraryMonodromy.SerreSequence

@[expose] public section

/-! The projected-simplex filtration is bounded and its abutment is
the cohomology of the total space with the pulled-back local system. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable (k : Type u) [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    (L : System k X)

theorem bounded : (complex k π L).Bounded where
  full := exhaustive π
  zero := separated π

def abutment (t : ℤ) : (complex k π L).Abutment t
    (((data k Y).cochains.cohomology.H t).obj ((pullback π).obj L)) := by
  have full : ∀ i, (filtrationData k π).F 0 i L = ⊤ := fun _ => filt_full π le_rfl
  cases t with
  | ofNat n =>
    cases n with
    | zero => exact (filtrationData k π).abutment L full 0
    | succ n => exact (filtrationData k π).abutment L full ↑(n+1)
  | negSucc i => exact (filtrationData k π).abutment L full (Int.negSucc i)

end Monodromy.Singular
