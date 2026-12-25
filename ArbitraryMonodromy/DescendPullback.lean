module

public import ArbitraryMonodromy.CoboundaryProduct
public import ArbitraryMonodromy.SingularPullback

@[expose] public section

/-! Local cochains on the total space viewed as functors in systems
on the base. Pullback also preserves the cochain Leibniz law. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {E : Type z} [TopologicalSpace E]

namespace CochainData

def Leibniz (D : CochainData.{u,v,w} k X) : Prop :=
  ∀ {L M N} (c : Pair L M N) {a b t : ℕ} (e : a+b=t)
    (x : (D.C a).obj L) (y : (D.C b).obj M),
    D.d t N (D.cup c a b t e x y) =
      D.cup c (a+1) b (t+1) (by omega) (D.d a L x) y +
      (-1 : k)^a • D.cup c a (b+1) (t+1) (by omega) x (D.d b M y)

def pullback (D : CochainData.{u,z,w} k E) (f : C(E,X)) : CochainData.{u,v,w} k X where
  C n := LocalSystems.pullback f ⋙ D.C n
  additive n := by have := D.additive n; infer_instance
  d n L := D.d n ((LocalSystems.pullback f).obj L)
  dd n L := D.dd n _
  d_natural n _ _ g := D.d_natural n ((LocalSystems.pullback f).map g)
  sectionC x := D.sectionC (x.pullback f)
  section_closed x := D.section_closed (x.pullback f)
  natural g x := D.natural ((LocalSystems.pullback f).map g) (x.pullback f)
  cup c := D.cup (c.pullback f)
  closed c := D.closed (c.pullback f)
  boundary_left c := D.boundary_left (c.pullback f)
  boundary_right c := D.boundary_right (c.pullback f)
  left_unit c a x y := D.left_unit (c.pullback f) a (x.pullback f) y
  right_unit c a x y := D.right_unit (c.pullback f) a x (y.pullback f)
  cup_natural H := D.cup_natural (H.pullback f)

theorem Leibniz.pullback {D : CochainData.{u,z,w} k E} (h : D.Leibniz)
    (f : C(E,X)) : (D.pullback f).Leibniz :=
  fun {_ _ _} c {_ _ _} e x y => h (c.pullback f) e x y

end CochainData

theorem SimplexData.cochains_leibniz (S : SimplexData.{u,v,w} k X) : S.cochains.Leibniz :=
  fun {_ _ _} c {_ _ _} e x y => S.leibniz c e x y

end Monodromy.LocalSystems
