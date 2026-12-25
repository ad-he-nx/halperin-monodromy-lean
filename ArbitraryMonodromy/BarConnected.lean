module

public import ArbitraryMonodromy.FilteredDeckShape
public import ArbitraryMonodromy.DescendDegeneracy

@[expose] public section

/-! A simple connectivity criterion expressed using edges and triangles. -/
namespace Monodromy.PL.Shape
open LocalSystems.SimplexData

def Based (S : Shape) (v : S.obj 0) : Prop :=
  (∀ w : S.obj 0, ∃ a : S.obj 1, S.face a (omitAt 0 1) = v ∧ S.face a (omitAt 0 0) = w) ∧
  ∀ a b c : S.obj 1, S.face a (omitAt 0 1) = v → S.face b (omitAt 0 1) = v →
    S.face a (omitAt 0 0) = S.face c (omitAt 0 1) →
    S.face b (omitAt 0 0) = S.face c (omitAt 0 0) →
    ∃ t : S.obj 2, S.face t (omitAt 1 2) = a ∧ S.face t (omitAt 1 1) = b ∧
      S.face t (omitAt 1 0) = c

end Monodromy.PL.Shape
