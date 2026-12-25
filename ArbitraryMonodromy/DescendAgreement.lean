module

public import ArbitraryMonodromy.DescendLiftEquiv
public import ArbitraryMonodromy.SingularLiftRetraction
public import ArbitraryMonodromy.SingularRetraction

@[expose] public section

/-! Relative simplex lifting supplies both comparison isomorphisms
used by the absolute row formula. -/

namespace Monodromy.Singular.Fib.SerreLifting
universe u v w
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {π : C(Y,X)}

theorem agreement (h : SerreLifting π) (k : Type u) [Field k] : Lift.Agreement k π where
  simplex _ _ _ := h.simplex (ModuleCat.of k k) _ _ _
  restrict s V n := h.lift V s n

end Monodromy.Singular.Fib.SerreLifting
