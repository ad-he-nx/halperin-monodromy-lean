module

public import ArbitraryMonodromy.Serre
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-! Local systems on a topological space as functors on its fundamental
groupoid. A choice of paths from the basepoint produces the local system
associated to a representation of the fundamental group. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

abbrev System (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  FundamentalGroupoid X ⥤ ModuleCat.{u} k

def stalk (L : System k X) : Rep.{u} k (FundamentalGroup X b) :=
  Rep.of (G := FundamentalGroup X b) (X := (L.obj ⟨b⟩)) {
    toFun g := (L.map g.asHom).hom
    map_one' := by
      change (L.map (𝟙 _)).hom = _
      rw [L.map_id]; rfl
    map_mul' := by
      intro g h
      rw [CategoryTheory.End.mul_asHom,L.map_comp]
      rfl
  }

variable [PathConnectedSpace X]

def path (x : FundamentalGroupoid X) : FundamentalGroupoid.mk b ≅ x :=
  (Groupoid.isoEquivHom _ _).symm (⟦PathConnectedSpace.somePath b x.as⟧ : FundamentalGroupoid.mk b ⟶ x)

variable {x y z : FundamentalGroupoid X}

def loop (f : x ⟶ y) : FundamentalGroup X b :=
  .of ((path b x).hom ≫ f ≫ (path b y).inv)

lemma loop_id (x : FundamentalGroupoid X) : loop b (𝟙 x) = 1 := by
  simp [loop]
  rfl

lemma loop_comp (f : x ⟶ y) (g : y ⟶ z) : loop b (f ≫ g) = loop b g * loop b f := by
  change _ = CategoryTheory.End.of ((loop b f).asHom ≫ (loop b g).asHom)
  simp [loop]

abbrev system (M : Rep.{u} k (FundamentalGroup X b)) : System k X where
  obj _ := ModuleCat.of k M
  map f := ModuleCat.ofHom (M.ρ (loop b f))
  map_id x := by rw [loop_id,map_one]; rfl
  map_comp f g := by rw [loop_comp,map_mul]; rfl

def change {M N : Rep.{u} k (FundamentalGroup X b)} (f : M ⟶ N) : system b M ⟶ system b N where
  app _ := ModuleCat.ofHom f.hom.toLinearMap
  naturality x y g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact Rep.hom_comm_apply f (loop b g) m

def associate : Rep.{u} k (FundamentalGroup X b) ⥤ System k X where
  obj := system b
  map := change b
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Every local system comes from the representation on its stalk. -/
def restore (L : System k X) : system b (stalk b L) ≅ L :=
  NatIso.ofComponents (fun x => L.mapIso (path b x)) (by
    intro x y f
    change L.map (loop b f).asHom ≫ L.map (path b y).hom = L.map (path b x).hom ≫ L.map f
    rw [← L.map_comp,← L.map_comp]
    simp [loop])

end Monodromy.LocalSystems
