module

public import ArbitraryMonodromy.CoboundaryProduct
public import ArbitraryMonodromy.Descend

@[expose] public section

/-! A normalized cochain vanishes on all lower-dimensional factorizations. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L : System k X} {n m : ℕ}


def Normal (x : (S.C n).obj L) : Prop :=
  ∀ (m : ℕ), m < n → ∀ f : Fin (n+1) →o Fin (m+1), S.pull L f x = 0

lemma normal_zero (x : (S.C 0).obj L) : S.Normal x :=
  fun _ h => (Nat.not_lt_zero _ h).elim

lemma normal_vanish : S.Normal (0 : (S.C n).obj L) :=
  fun _ _ f => map_zero (S.pull L f)

end Monodromy.LocalSystems.SimplexData
