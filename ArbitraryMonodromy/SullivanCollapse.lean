module

public import ArbitraryMonodromy.SullivanStructure
public import ArbitraryMonodromy.FilteredDiskEdge

@[expose] public section

/-! The positive-Euler application for a finite polynomial–exterior model. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {π : C(Y,X)}
    {A : Type u} [CommRing A] [Algebra k A]

open Monodromy.Pure
namespace Fib.DiskLifting
variable (h : DiskLifting π) (b : X)

include h in
/-- The positive-Euler conclusion for a fibre with a finite minimal-model comparison.
No complete-intersection or odd-vanishing hypothesis is used here. -/
theorem positive [CharZero k] (M : Sullivan.Data k (fibre π b))
    (finite : (Function.support (numbers k (fibre π b))).Finite)
    (pos : 0 < euler (numbers k (fibre π b))) :
    Pages.Collapse (sequence k π).obj := by
  obtain ⟨W,he⟩ := M.structure_theorem finite pos
  exact h.theorem_one b (M.presentation finite pos) W he

/-- The invariant-cycle statement with the same model assumptions. -/
theorem positive_edge [CharZero k] (M : Sullivan.Data k (fibre π b))
    (finite : (Function.support (numbers k (fibre π b))).Finite)
    (pos : 0 < euler (numbers k (fibre π b))) (n : ℕ) (x : H k (fibre π b) n) :
    x ∈ LinearMap.range (mapH k (Vertical.inc π b) n) ↔
      ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b,
        (h.serre.condition k).move g n x = x := by
  obtain ⟨W,he⟩ := M.structure_theorem finite pos
  exact h.scalar_invariant_cycles b (M.presentation finite pos) W he (.inl inferInstance) n x

end Fib.DiskLifting

end Monodromy.Singular
