module

public import ArbitraryMonodromy.DescendTransgression
public import ArbitraryMonodromy.DescendScalarColumn
public import ArbitraryMonodromy.DescendPathFibration
public import ArbitraryMonodromy.DescendLoopStage

@[expose] public section

/-! The transgression in the based path fibration implements the
degree shift at the first positive cohomology group. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {n : ℕ}

namespace Fib.SerreLifting
variable {π : C(Y,X)} (h : SerreLifting π) (b : X) [ContractibleSpace Y]
variable [PathConnectedSpace (fibre π b)]

def transgression (van : ∀ i : ℕ, i < n → Subsingleton (H k (fibre π b) (i+1))) :
    H k (fibre π b) (n+1) ≃ₗ[k] H k X (n+2) := by
  have a : (T k π).E 2 (0,n+1) ≃ₗ[k] H k (fibre π b) (n+1) := by
    rw [show (n:ℤ)+1 = ↑(n+1) by omega,show (2:ℤ) = 1+1 from rfl]
    exact h.column b k _
  have d : (T k π).E 2 (n+2,0) ≃ₗ[k] H k X (n+2) := by
    rw [show (n:ℤ)+2 = ↑(n+2) by omega]
    exact h.bottom b k _
  exact a.symm.trans ((h.upperPage b van).symm.trans
    ((LinearEquiv.ofBijective _ (transgression_bijective k π n)).trans
      ((h.lowerPage b van).trans d)))

end Fib.SerreLifting

namespace Hurewicz
open BasedPath
variable (x : X)

def loopStep (van : ∀ i : ℕ, i < n → Subsingleton (H k (Path x x) (i+1))) :
    H k (Path x x) (n+1) ≃ₗ[k] H k X (n+2) := by
  have := BasedPath.contractible x
  have := loops_connected x
  have := (loops x).symm.pathConnectedSpace
  let e := homotopyEquiv (ModuleCat.of k k) (loops x).toHomotopyEquiv
  have hv (i : ℕ) (hi : i < n) :
      Subsingleton (H k (Fib.fibre (endpoint x) x) (i+1)) := by
    have := van i hi
    exact (e (i+1)).symm.injective.subsingleton
  exact (e (n+1)).trans ((disk x).serre.transgression x hv)

end Hurewicz
end Monodromy.Singular
