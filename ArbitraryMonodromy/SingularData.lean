module

public import ArbitraryMonodromy.SingularCochains
public import ArbitraryMonodromy.SimplexData

@[expose] public section

/-! The coefficient pairings act pointwise on singular cochains.
Their compatibility with simplex maps is the naturality of the pairing
on transport along the edge between the two first vertices. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {l m n : ℕ} {L M N : System k X}

def mul (c : Pair L M N) (n : ℕ) : (C n).obj L →ₗ[k] (C n).obj M →ₗ[k] (C n).obj N where
  toFun x := {
    toFun y σ := c.bil _ (x σ) (y σ)
    map_add' _ _ := funext fun _ => map_add _ _ _
    map_smul' _ _ := funext fun _ => map_smul _ _ _
  }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply funext
    intro σ
    exact DFunLike.congr_fun (map_add (c.bil _) (x σ) (y σ)) (z σ)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    apply funext
    intro σ
    exact DFunLike.congr_fun (map_smul (c.bil _) a (x σ)) (z σ)

lemma pull_mul (c : Pair L M N) (f : Fin (m+1) →o Fin (n+1)) (x : (C m).obj L) (y : (C m).obj M) :
    pull N f (mul c m x y) = mul c n (pull L f x) (pull M f y) :=
  funext fun σ => (c.natural (edge σ (onDelta f (first m)) (first n))
    (x (σ.comp (onDelta f))) (y (σ.comp (onDelta f)))).symm

lemma mul_natural {L' M' N' : System k X} {c : Pair L M N} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'} (H : Square c d f g h)
    (n : ℕ) (x : (C n).obj L) (y : (C n).obj M) :
    ((C n).map h).hom (mul c n x y) = mul d n (((C n).map f).hom x) (((C n).map g).hom y) :=
  funext fun σ => H _ (x σ) (y σ)

def sectionC (n : ℕ) (u : Global L) : (C n).obj L := fun σ => u.val ⟨σ (first n)⟩

lemma pull_section (f : Fin (m+1) →o Fin (n+1)) (u : Global L) :
    pull L f (sectionC m u) = sectionC n u :=
  funext fun σ => u.property (edge σ (onDelta f (first m)) (first n))

def data (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :
    SimplexData.{u,v,max u v} k X where
  C := C
  additive := additive
  pull L _ _ f := pull L f
  pull_comp L _ _ _ f g := pull_comp L f g
  pull_id := pull_id
  pull_natural u _ _ := pull_natural u
  mul := mul
  pull_mul c _ _ := pull_mul c
  mul_natural := mul_natural
  sectionC n _ := sectionC n
  pull_section f u := pull_section f u
  natural _ _ _ _ _ := rfl
  left_unit _ _ _ _ := rfl
  right_unit _ _ _ _ := rfl

end Monodromy.Singular
