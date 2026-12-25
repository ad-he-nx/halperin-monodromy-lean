module

public import ArbitraryMonodromy.LocalCup

@[expose] public section

/-! Pullback of a local system, its global sections and pairings along
a continuous map by precomposition with the induced fundamental groupoid
functor. No path-connectedness or fibration hypothesis is needed. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {E : Type w} [TopologicalSpace E] {L M N : System k X}

abbrev pullback (f : C(E,X)) : System k X ⥤ System k E :=
  (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f)

instance pullback_additive (f : C(E,X)) : (pullback (k := k) f).Additive where
  map_add := by intros; rfl

def Global.pullback (f : C(E,X)) (u : Global L) :
    Global ((LocalSystems.pullback f).obj L) :=
  ⟨fun p => u.val ⟨f p.as⟩,fun g => u.property ((FundamentalGroupoid.map f).map g)⟩

def Pair.pullback (f : C(E,X)) (c : Pair L M N) :
    Pair ((LocalSystems.pullback f).obj L) ((LocalSystems.pullback f).obj M)
      ((LocalSystems.pullback f).obj N) where
  bil p := c.bil ⟨f p.as⟩
  natural g := c.natural ((FundamentalGroupoid.map f).map g)

lemma Square.pullback (f : C(E,X)) {L' M' N' : System k X} {c : Pair L M N} {d : Pair L' M' N'}
    {g : L ⟶ L'} {h : M ⟶ M'} {i : N ⟶ N'} (H : Square c d g h i) :
    Square (c.pullback f) (d.pullback f) ((LocalSystems.pullback f).map g)
      ((LocalSystems.pullback f).map h) ((LocalSystems.pullback f).map i) :=
  fun p => H ⟨f p.as⟩

lemma Global.pullback_map (f : C(E,X)) (g : L ⟶ M) (u : Global L) :
    (u.map g).pullback f = (u.pullback f).map ((LocalSystems.pullback f).map g) := rfl

lemma Pair.pullback_left (f : C(E,X)) (c : Pair L M N) (u : Global L) :
    (c.pullback f).left (u.pullback f) = (LocalSystems.pullback f).map (c.left u) := rfl

lemma Pair.pullback_right (f : C(E,X)) (c : Pair L M N) (u : Global M) :
    (c.pullback f).right (u.pullback f) = (LocalSystems.pullback f).map (c.right u) := rfl

end Monodromy.LocalSystems
