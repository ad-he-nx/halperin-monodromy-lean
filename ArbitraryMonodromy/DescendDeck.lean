module

public import ArbitraryMonodromy.DescendTwistedRead
public import ArbitraryMonodromy.SingularSemi

@[expose] public section

/-! Labelled singular simplices. The label is the path class from the
basepoint to the first vertex, in the coordinates of the chosen paths
in the fundamental groupoid. All simplices are used. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems LocalSystems.SimplexData CategoryTheory Fib.RelativeRead

variable {X : Type} [TopologicalSpace X] {n l m : ℕ}

abbrev G (b : X) := FundamentalGroup X b
abbrev Simple (b : X) (n : ℕ) := Simplex X n × G b
abbrev W (b : X) (n : ℕ) := Simple b n → ℚ

variable [PathConnectedSpace X] (b : X)

def face (s : Simple b n) (f : Fin (m+1) →o Fin (n+1)) : Simple b m :=
  (s.1.comp (onDelta f), turn b s.1 f * s.2)

lemma turn_comp (s : Simplex X n) (g : Fin (m+1) →o Fin (n+1))
    (f : Fin (l+1) →o Fin (m+1)) :
    turn b s (g.comp f) = turn b (s.comp (onDelta g)) f * turn b s g := by
  rw [turn,turn,turn,edge_comp,← loop_comp,edge_trans,onDelta_comp]
  rfl

lemma face_comp (s : Simple b n) (g : Fin (m+1) →o Fin (n+1))
    (f : Fin (l+1) →o Fin (m+1)) :
    face b (face b s g) f = face b s (g.comp f) := by
  simp only [face,turn_comp,onDelta_comp,mul_assoc]
  rfl

lemma face_id (s : Simple b n) : face b s (OrderHom.id (α := Fin (n+1))) = s := by
  rw [face,turn,onDelta_id,ContinuousMap.id_apply,edge_refl,loop_id,one_mul]
  rfl

variable {L M N : System ℚ Unit}
local notation "pt" => (FundamentalGroupoid.mk ())

def spaces (b : X) (n : ℕ) : System ℚ Unit ⥤ ModuleCat ℚ where
  obj L := ModuleCat.of ℚ (Simple b n → L.obj pt)
  map f := ModuleCat.ofHom {
    toFun := fun x a => (f.app pt).hom (x a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

def times (b : X) (c : Pair L M N) (n : ℕ) :
    (Simple b n → L.obj pt) →ₗ[ℚ] (Simple b n → M.obj pt) →ₗ[ℚ] (Simple b n → N.obj pt) where
  toFun x := {
    toFun y a := c.bil pt (x a) (y a)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _ }
  map_add' x y := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_add (c.bil pt) (x a) (y a)) (z a)
  map_smul' r x := LinearMap.ext fun z => funext fun a =>
    DFunLike.congr_fun (map_smul (c.bil pt) r (x a)) (z a)

def data (b : X) : SimplexData.{0,0,0} ℚ Unit where
  C := spaces b
  additive _ := ⟨ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)⟩
  pull _ _ _ f := {
    toFun := fun x a => x (face b a f)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  pull_comp _ _ _ _ f g x := funext fun a => congrArg x (face_comp b a g f)
  pull_id _ _ x := funext fun a => congrArg x (face_id b a)
  pull_natural _ _ _ _ _ := rfl
  mul := times b
  pull_mul _ _ _ _ _ _ := rfl
  mul_natural h _ x y := funext fun a => h pt (x a) (y a)
  sectionC _ _ u := fun _ => u.val pt
  pull_section _ _ := rfl
  natural _ _ _ _ _ := rfl
  left_unit _ _ _ _ := rfl
  right_unit _ _ _ _ := rfl

abbrev D (b : X) := (data b).cochains
abbrev d (b : X) (n : ℕ) : W b n →ₗ[ℚ] W b (n+1) :=
  (D b).d n (Scalar.L ℚ Unit)
abbrev Z (b : X) (n : ℕ) := (D b).cycles n (Scalar.L ℚ Unit)
abbrev H (b : X) (n : ℕ) := (D b).Group n (Scalar.L ℚ Unit)
abbrev cls {b : X} : Z b n →ₗ[ℚ] H b n := (D b).toH n _

abbrev cupH {b : X} {i j : ℕ} : H b i →ₗ[ℚ] H b j →ₗ[ℚ] H b (i+j) :=
  (D b).natCup (scalarPair ℚ Unit) i j (i+j) rfl

lemma d_apply {b : X} (x : W b n) (s : Simple b (n+1)) :
    d b n x s = ∑ i ∈ Finset.range (n+2), (-1:ℚ)^i • x (face b s (omitAt n i)) := by
  let ev : ((data b).C (n+1)).obj (Scalar.L ℚ Unit) →ₗ[ℚ] ℚ := LinearMap.proj s
  have e := congrArg ev ((data b).d_apply n (Scalar.L ℚ Unit) x)
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

def semi (b : X) : Semi where
  obj := Simple b
  face s i := face b s (omitAt _ i)
  twice s i j h := by rw [face_comp,face_comp,two_faces _ i j h]
  large s i h := by rw [Semi.omit_large _ i h]

def forget (b : X) : Semi.Map (semi b) (Semi.singular X) where
  app s := s.1
  face _ _ := rfl

def theory (b : X) : Semi.Theory (ModuleCat.of ℚ ℚ) (semi b) (D b) where
  ev _ := LinearEquiv.refl _ _
  d x a := d_apply x a

def copy (b : X) (n : ℕ) : Scalar.co ℚ X n →ₗ[ℚ] W b n :=
  LinearMap.funLeft ℚ ℚ Prod.fst

omit [PathConnectedSpace X] in
lemma copy_apply (x : Scalar.co ℚ X n) (s : Simple b n) : copy b n x s = x s.1 := rfl

lemma copy_d (x : Scalar.co ℚ X n) : d b n (copy b n x) = copy b (n+1) (Scalar.d x) := by
  funext s
  rw [d_apply,copy_apply,ordinaryD_apply]
  rfl

def copyZ (b : X) (n : ℕ) : Scalar.Z ℚ X n →ₗ[ℚ] Z b n :=
  (theory b).cycles (Semi.classicalTheory X _) (forget b) n

def pull (b : X) (n : ℕ) : Singular.H ℚ X n →ₗ[ℚ] H b n :=
  (theory b).induce (Semi.classicalTheory X _) (forget b) n

lemma copyZ_val (x : Scalar.Z ℚ X n) : (copyZ b n x).val = copy b n x.val := rfl

lemma pull_cls (x : Scalar.Z ℚ X n) : pull b n (Scalar.cls x) = cls (copyZ b n x) := rfl

end Monodromy.Singular.Deck
