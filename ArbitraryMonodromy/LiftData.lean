module

public import ArbitraryMonodromy.Lift

@[expose] public section

/-! Ordinary cochains on the simplicial lifts over a simplex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}

namespace Lift
variable {L M N : System k Unit} {V : ModuleCat.{u} k}
local notation "pt" => (FundamentalGroupoid.mk ())

def spaces (k : Type u) [Field k] (π : C(Y,X)) (s : Simplex X p) (n : ℕ) :
    System k Unit ⥤ ModuleCat.{max u w} k where
  obj L := ModuleCat.of k (Lift π s n → L.obj pt)
  map f := ModuleCat.ofHom {
    toFun := fun x a => (f.app pt).hom (x a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def times (π : C(Y,X)) (s : Simplex X p) (c : Pair L M N) (n : ℕ) :
    (Lift π s n → L.obj pt) →ₗ[k] (Lift π s n → M.obj pt) →ₗ[k] (Lift π s n → N.obj pt) where
  toFun x := {
    toFun y a := c.bil pt (x a) (y a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_add' x y := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_add (c.bil pt) (x a) (y a)) (z a)
  map_smul' r x := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_smul (c.bil pt) r (x a)) (z a)

def data (k : Type u) [Field k] (π : C(Y,X)) (s : Simplex X p) :
    SimplexData.{u,0,max u w} k Unit where
  C := spaces k π s
  additive _ := ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩
  pull _ _ _ f := {
    toFun := fun x a => x (a.face f)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  pull_comp _ _ _ _ f g x := funext fun a => congrArg x (a.face_face g f)
  pull_id _ _ x := funext fun a => congrArg x a.face_id
  pull_natural _ _ _ _ _ := rfl
  mul := times π s
  pull_mul _ _ _ _ _ _ := rfl
  mul_natural h _ x y := funext fun a => h pt (x a) (y a)
  sectionC _ _ u := fun _ => u.val pt
  pull_section _ _ := rfl
  natural _ _ _ _ _ := rfl
  left_unit _ _ _ _ := rfl
  right_unit _ _ _ _ := rfl

abbrev D (k : Type u) [Field k] (π : C(Y,X)) (s : Simplex X p) := (data k π s).cochains

abbrev d (π : C(Y,X)) (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ) :
    (Lift π s n → V) →ₗ[k] (Lift π s (n+1) → V) :=
  (D k π s).d n (constant Unit V)

abbrev H (π : C(Y,X)) (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ) :=
  (D k π s).Group n (constant Unit V)

lemma d_apply (x : Lift π s n → V) (a : Lift π s (n+1)) :
    d π s V n x a = ∑ i ∈ Finset.range (n+2), (-1:k)^i •
      x (a.face (SimplexData.omitAt n i)) := by
  let ev : ((data k π s).C (n+1)).obj (constant Unit V) →ₗ[k] V := LinearMap.proj a
  have e := congrArg ev ((data k π s).d_apply n (constant Unit V) x)
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end Lift

end Monodromy.Singular
