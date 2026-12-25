module

public import ArbitraryMonodromy.FilteredDeckShape
public import ArbitraryMonodromy.SingularSemi

@[expose] public section

/-! Ordinary scalar cochains of a simplicial set. -/

noncomputable section
namespace Monodromy.PL.Shape
open Singular LocalSystems LocalSystems.SimplexData CategoryTheory
variable {n l m : ℕ}

abbrev W (A : Shape) (n : ℕ) := A.obj n → ℚ

variable {L M N : System ℚ Unit}
local notation "pt" => (FundamentalGroupoid.mk ())

def spaces (A : Shape) (n : ℕ) : System ℚ Unit ⥤ ModuleCat ℚ where
  obj L := ModuleCat.of ℚ (A.obj n → L.obj pt)
  map f := ModuleCat.ofHom {
    toFun := fun x a => (f.app pt).hom (x a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def times (A : Shape) (c : Pair L M N) (n : ℕ) :
    (A.obj n → L.obj pt) →ₗ[ℚ] (A.obj n → M.obj pt) →ₗ[ℚ] (A.obj n → N.obj pt) where
  toFun x := {
    toFun y a := c.bil pt (x a) (y a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_add' x y := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_add (c.bil pt) (x a) (y a)) (z a)
  map_smul' r x := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_smul (c.bil pt) r (x a)) (z a)

def data (A : Shape) : SimplexData.{0,0,0} ℚ Unit where
  C := spaces A
  additive _ := ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩
  pull _ _ _ f := {
    toFun := fun x a => x (A.face a f)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  pull_comp _ _ _ _ f g x := funext fun a => congrArg x (face_comp A a g f)
  pull_id _ _ x := funext fun a => congrArg x (face_id A a)
  pull_natural _ _ _ _ _ := rfl
  mul := times A
  pull_mul _ _ _ _ _ _ := rfl
  mul_natural h _ x y := funext fun a => h pt (x a) (y a)
  sectionC _ _ u := fun _ => u.val pt
  pull_section _ _ := rfl
  natural _ _ _ _ _ := rfl
  left_unit _ _ _ _ := rfl
  right_unit _ _ _ _ := rfl

abbrev D (A : Shape) := (data A).cochains
abbrev d (A : Shape) (n : ℕ) : W A n →ₗ[ℚ] W A (n+1) :=
  (D A).d n (constant Unit (ModuleCat.of ℚ ℚ))
abbrev Z (A : Shape) (n : ℕ) := (D A).cycles n (constant Unit (ModuleCat.of ℚ ℚ))
abbrev H (A : Shape) (n : ℕ) := (D A).Group n (constant Unit (ModuleCat.of ℚ ℚ))
abbrev cls {A : Shape} : Z A n →ₗ[ℚ] H A n := (D A).toH n _

abbrev cupH {A : Shape} {i j : ℕ} : H A i →ₗ[ℚ] H A j →ₗ[ℚ] H A (i+j) :=
  (D A).natCup (scalarPair ℚ Unit) i j (i+j) rfl

lemma d_apply {A : Shape} (x : W A n) (s : A.obj (n+1)) :
    d A n x s = ∑ i ∈ Finset.range (n+2), (-1:ℚ)^i • x (A.face s (omitAt n i)) := by
  let ev : ((data A).C (n+1)).obj (constant Unit (ModuleCat.of ℚ ℚ)) →ₗ[ℚ] ℚ := LinearMap.proj s
  have e := congrArg ev ((data A).d_apply n (constant Unit (ModuleCat.of ℚ ℚ)) x)
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

def semi (A : Shape) : Semi where
  obj := A.obj
  face s i := A.face s (omitAt _ i)
  twice s i j h := by rw [face_comp,face_comp,two_faces _ i j h]
  large s i h := by rw [Semi.omit_large _ i h]

def theory (A : Shape) : Semi.Theory (ModuleCat.of ℚ ℚ) (semi A) (D A) where
  ev _ := LinearEquiv.refl _ _
  d x a := d_apply x a


namespace Hom
variable {A B C : Shape}

def semiMap (f : A.Hom B) : Semi.Map A.semi B.semi where
  app s := f.app _ s
  face s i := (f.natural s (omitAt _ i)).symm

def pullZ (f : A.Hom B) (n : ℕ) : B.Z n →ₗ[ℚ] A.Z n :=
  A.theory.cycles B.theory f.semiMap n

def pullH (f : A.Hom B) (n : ℕ) : B.H n →ₗ[ℚ] A.H n :=
  A.theory.induce B.theory f.semiMap n

lemma pullZ_val (f : A.Hom B) (x : B.Z n) (s : A.obj n) :
    (f.pullZ n x).val s = x.val (f.app n s) := rfl

lemma pullH_cls (f : A.Hom B) (x : B.Z n) : f.pullH n (cls x) = cls (f.pullZ n x) := rfl

end Hom
end Monodromy.PL.Shape
