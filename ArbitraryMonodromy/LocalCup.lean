module

public import ArbitraryMonodromy.Basepoint

@[expose] public section

/-! Cup products, sections and fibrewise pairings of local systems on
a space. Restricting to systems associated to representations gives the
cohomology operations used in the coefficient argument. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

abbrev Global (L : System k X) :=
  {u : ∀ x, L.obj x // ∀ {x y} (f : x ⟶ y), (L.map f).hom (u x) = u y}

def Global.map (f : L ⟶ M) (u : Global L) : Global M :=
  ⟨fun x => (f.app x).hom (u.val x),by
    intro x y g
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← f.naturality,ModuleCat.hom_comp,
      LinearMap.comp_apply,u.property]⟩

structure Pair (L M N : System k X) where
  bil : ∀ x, L.obj x →ₗ[k] M.obj x →ₗ[k] N.obj x
  natural : ∀ {x y} (f : x ⟶ y) a b,
    bil y ((L.map f).hom a) ((M.map f).hom b) = (N.map f).hom (bil x a b)

def Pair.left (c : Pair L M N) (u : Global L) : M ⟶ N where
  app x := ModuleCat.ofHom (c.bil x (u.val x))
  naturality x y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have e := c.natural f (u.val x) a
    rw [u.property] at e
    exact e

def Pair.right (c : Pair L M N) (v : Global M) : L ⟶ N where
  app x := ModuleCat.ofHom ((c.bil x).flip (v.val x))
  naturality x y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have e := c.natural f a (v.val x)
    rw [v.property] at e
    exact e

/-- Compatibility of three coefficient maps with the two pairings. -/
def Square {L' M' N' : System k X} (c : Pair L M N) (d : Pair L' M' N')
    (f : L ⟶ L') (g : M ⟶ M') (h : N ⟶ N') : Prop :=
  ∀ x a b, (h.app x).hom (c.bil x a b) = d.bil x ((f.app x).hom a) ((g.app x).hom b)

/-- Base cohomology with local systems. The only required H⁰ laws
are naturality for global sections and cup product with a section. -/
structure Cohomology (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] where
  H : ℤ → (System k X ⥤ ModuleCat.{w} k)
  additive : ∀ a, (H a).Additive
  cl : ∀ {M}, Global M → (H 0).obj M
  natural : ∀ {M N} (f : M ⟶ N) x, cl (Global.map f x) = ((H 0).map f).hom (cl x)
  cup : ∀ {L M N} (_ : Pair L M N) (a b t : ℤ), a+b = t →
    (H a).obj L →ₗ[k] (H b).obj M →ₗ[k] (H t).obj N
  left_unit : ∀ {L M N} (c : Pair L M N) a u x,
    cup c 0 a a (zero_add a) (cl u) x = ((H a).map (c.left u)).hom x
  right_unit : ∀ {L M N} (c : Pair L M N) a x v,
    cup c a 0 a (add_zero a) x (cl v) = ((H a).map (c.right v)).hom x
  cup_natural : ∀ {L M N L' M' N'} {c : Pair L M N} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'}, Square c d f g h →
    ∀ a b t e x y, ((H t).map h).hom (cup c a b t e x y) =
      cup d a b t e (((H a).map f).hom x) (((H b).map g).hom y)

variable [PathConnectedSpace X] {U V W : Rep.{u} k (FundamentalGroup X b)}

def constantSection (u : Coefficients.Fixed U) : Global (system b U) :=
  ⟨fun _ => u.val,fun {_ _} f => u.property (loop b f)⟩

def associatedPair (c : Coefficients.Pair U V W) :
    Pair (system b U) (system b V) (system b W) where
  bil _ := c.bil
  natural f := c.comm (loop b f)

instance : (associate (k := k) b).Additive where
  map_add := by intros; ext; rfl

def Cohomology.base (C : Cohomology.{u,v,w} k X) : Serre.Base.{u,v,w} k (FundamentalGroup X b) where
  H a := associate b ⋙ C.H a
  additive a := by have := C.additive a; infer_instance
  cl u := C.cl (constantSection b u)
  natural f u := C.natural (change b f) (constantSection b u)
  cup c := C.cup (associatedPair b c)
  left_unit c a u x := C.left_unit (associatedPair b c) a (constantSection b u) x
  right_unit c a x v := C.right_unit (associatedPair b c) a x (constantSection b v)

end Monodromy.LocalSystems
