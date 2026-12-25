module

public import ArbitraryMonodromy.LocalCup

@[expose] public section

/-! Local coefficient cochains and the properties needed to descend their products. -/
namespace Monodromy.LocalSystems
open CategoryTheory
universe u v w

structure CochainData (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] where
  C : ℕ → (System k X ⥤ ModuleCat.{w} k)
  additive : ∀ n, (C n).Additive
  d : ∀ (n : ℕ) (L : System k X), (C n).obj L →ₗ[k] (C (n+1)).obj L
  dd : ∀ n L x, d (n+1) L (d n L x) = 0
  d_natural : ∀ n {L M} (f : L ⟶ M) x,
    d n M (((C n).map f).hom x) = ((C (n+1)).map f).hom (d n L x)
  sectionC : ∀ {L}, Global L → (C 0).obj L
  section_closed : ∀ {L} (u : Global L), d 0 L (sectionC u) = 0
  natural : ∀ {L M} (f : L ⟶ M) u, sectionC (Global.map f u) = ((C 0).map f).hom (sectionC u)
  cup : ∀ {L M N} (_ : Pair L M N) (a b t : ℕ), a+b = t →
    (C a).obj L →ₗ[k] (C b).obj M →ₗ[k] (C t).obj N
  closed : ∀ {L M N} (c : Pair L M N) a b t e x y, d a L x = 0 → d b M y = 0 →
    d t N (cup c a b t e x y) = 0
  boundary_left : ∀ {L M N} (c : Pair L M N) a b t (e : a+b=t) x y, d b M y = 0 →
    ∃ z, d t N z = cup c (a+1) b (t+1) (by omega) (d a L x) y
  boundary_right : ∀ {L M N} (c : Pair L M N) a b t (e : a+b=t) x y, d a L x = 0 →
    ∃ z, d t N z = cup c a (b+1) (t+1) (by omega) x (d b M y)
  left_unit : ∀ {L M N} (c : Pair L M N) a u x,
    cup c 0 a a (zero_add a) (sectionC u) x = ((C a).map (c.left u)).hom x
  right_unit : ∀ {L M N} (c : Pair L M N) a x v,
    cup c a 0 a (add_zero a) x (sectionC v) = ((C a).map (c.right v)).hom x
  cup_natural : ∀ {L M N L' M' N'} {c : Pair L M N} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'}, Square c d f g h →
    ∀ a b t e x y, ((C t).map h).hom (cup c a b t e x y) =
      cup d a b t e (((C a).map f).hom x) (((C b).map g).hom y)

end Monodromy.LocalSystems
