module

public import ArbitraryMonodromy.DescendUCT

@[expose] public section

/-! Compatibility of the coefficient isomorphism with pullback,
linear maps of vector spaces, and cup products. -/

noncomputable section
namespace Monodromy.Singular.UCT
open LocalSystems CategoryTheory TensorProduct
universe u v w
variable {k : Type u} [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ)
    {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]


variable {Y : Type w} [TopologicalSpace Y]

lemma equiv_natural [FiniteDimensional k (H k X n)] (f : V →ₗ[k] W)
    (x : V ⊗[k] H k X n) :
    hom X n f (equiv X n V x) = equiv X n W (TensorProduct.map f LinearMap.id x) :=
  natural X n f x

variable {X}

lemma induce_hom (g : ContinuousMap Y X) (f : V →ₗ[k] W) (x : Ordinary (ModuleCat.of k V) X n) :
    induce (ModuleCat.of k W) g n (hom X n f x) =
      hom Y n f (induce (ModuleCat.of k V) g n x) :=
  preH_natural g (coeff X f) x

lemma induce_extend (g : ContinuousMap Y X) (x : V ⊗[k] H k X n) :
    induce (ModuleCat.of k V) g n (extend X n V x) =
      extend Y n V (TensorProduct.map LinearMap.id (mapH k g n) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v x => rw [map_tmul,LinearMap.id_apply,extend_tmul,extend_tmul,induce_hom]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma equiv_pullback [FiniteDimensional k (H k X n)] [FiniteDimensional k (H k Y n)]
    (g : ContinuousMap Y X) (x : V ⊗[k] H k X n) :
    induce (ModuleCat.of k V) g n (equiv X n V x) =
      equiv Y n V (TensorProduct.map LinearMap.id (mapH k g n) x) :=
  induce_extend n g x

def pair (X : Type v) [TopologicalSpace X] (B : V →ₗ[k] W →ₗ[k] U) :
    Pair (constant X (ModuleCat.of k V)) (constant X (ModuleCat.of k W))
      (constant X (ModuleCat.of k U)) where
  bil _ := B
  natural _ _ _ := rfl

def cup {a b : ℕ} (B : V →ₗ[k] W →ₗ[k] U) :
    Ordinary (ModuleCat.of k V) X a →ₗ[k] Ordinary (ModuleCat.of k W) X b →ₗ[k]
      Ordinary (ModuleCat.of k U) X (a+b) :=
  (D k X).natCup (pair X B) a b (a+b) rfl

lemma scalar_square (X : Type v) [TopologicalSpace X]
    (B : V →ₗ[k] W →ₗ[k] U) (v : V) (w : W) :
    Square (scalarPair k X) (pair X B) (coeff X (times v))
      (coeff X (times w)) (coeff X (times (B v w))) := by
  intro _ a b
  change k at a b
  change (a*b : k) • B v w = B ((a:k) • v) ((b:k) • w)
  rw [map_smul B,LinearMap.smul_apply,map_smul,mul_smul]

theorem extend_cup {a b : ℕ} (B : V →ₗ[k] W →ₗ[k] U) (v : V) (w : W)
    (x : H k X a) (y : H k X b) :
    cup B (extend X a V (v ⊗ₜ[k] x)) (extend X b W (w ⊗ₜ[k] y)) =
      extend X (a+b) U (B v w ⊗ₜ[k] cupH x y) :=
  ((D k X).natCup_natural a b (a+b) rfl (scalar_square X B v w) x y).symm

theorem equiv_cup {a b : ℕ} [FiniteDimensional k (H k X a)]
    [FiniteDimensional k (H k X b)] [FiniteDimensional k (H k X (a+b))]
    (B : V →ₗ[k] W →ₗ[k] U) (v : V) (w : W) (x : H k X a) (y : H k X b) :
    cup B (equiv X a V (v ⊗ₜ[k] x)) (equiv X b W (w ⊗ₜ[k] y)) =
      equiv X (a+b) U (B v w ⊗ₜ[k] cupH x y) :=
  extend_cup B v w x y

end Monodromy.Singular.UCT
