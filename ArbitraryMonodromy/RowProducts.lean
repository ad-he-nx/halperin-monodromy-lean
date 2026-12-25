module

public import ArbitraryMonodromy.FibreRows

@[expose] public section

/-! Pair the rows of two local systems by multiplying the homogeneous
fibre coordinates and applying the given coefficient pairing. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) {x y z : FundamentalGroupoid X}

namespace Fibre

def Graded : Prop := ∀ x i j a b, a ∈ F.grade x i → b ∈ F.grade x j → a*b ∈ F.grade x (i+j)

variable {F} (h : F.Graded) {i j l : ℤ}

def product (x : FundamentalGroupoid X) (e : i+j = l) :
    F.grade x i →ₗ[k] F.grade x j →ₗ[k] F.grade x l :=
  LinearMap.mk₂ k (fun a b => ⟨a.val*b.val, e ▸ h x i j _ _ a.property b.property⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

lemma product_map (e : i+j = l) (f : x ⟶ y) (a : F.grade x i) (b : F.grade x j) :
    product h y e (F.gradeMap f i a) (F.gradeMap f j b) =
      F.gradeMap f l (product h x e a b) := Subtype.ext (map_mul (F.map f) _ _).symm

def pair (c : Pair L M N) (e : i+j = l) : Pair (F.row L i) (F.row M j) (F.row N l) where
  bil x := TensorProduct.map₂ (c.bil x) (product h x e)
  natural := by
    intro x y g a b
    change L.obj x ⊗[k] F.grade x i at a
    change M.obj x ⊗[k] F.grade x j at b
    induction a using TensorProduct.inductionOn with
    | add a a' ha ha' => simp only [map_add,LinearMap.add_apply,ha,ha']
    | tmul u a =>
      induction b using TensorProduct.inductionOn with
      | add b b' hb hb' => simp only [map_add,hb,hb']
      | tmul v b =>
        change c.bil y ((L.map g).hom u) ((M.map g).hom v) ⊗ₜ[k]
            product h y e (F.gradeMap g i a) (F.gradeMap g j b) =
          (N.map g).hom (c.bil x u v) ⊗ₜ[k] F.gradeMap g l (product h x e a b)
        rw [c.natural,product_map]

variable [PathConnectedSpace X] {U V W : Rep.{u} k (FundamentalGroup X b)}

def toTotal (F : Fibre k A) (U : Rep.{u} k (FundamentalGroup X b)) (i : ℤ) :
    F.row (system b U) i ⟶ system b (Coefficients.total (F.action b) U) :=
  (F.rowIso b U i).hom ≫ change b (Serre.includeRow (F.action b) U i)

lemma square (c : Coefficients.Pair U V W) (e : i+j = l) :
    Square (pair h (associatedPair b c) e) (associatedPair b (Serre.withFibre (F.action b) c))
      (F.toTotal b U i) (F.toTotal b V j) (F.toTotal b W l) := by
  intro x a b'
  change U ⊗[k] F.grade x i at a
  change V ⊗[k] F.grade x j at b'
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' => simp only [map_add,LinearMap.add_apply,ha,ha']
  | tmul u a =>
    induction b' using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add,hz,hz']
    | tmul v a' =>
      change c.bil u v ⊗ₜ[k] F.map (path b x).inv (a.val*a'.val) =
        c.bil u v ⊗ₜ[k] (F.map (path b x).inv a.val * F.map (path b x).inv a'.val)
      rw [map_mul]

end Fibre
end Monodromy.LocalSystems
