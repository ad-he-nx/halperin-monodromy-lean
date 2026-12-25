module

public import ArbitraryMonodromy.Coefficients

@[expose] public section

/-! The identity tensor and dual multiplication. On the invariant class
associated to the identity, the coefficient product is exactly the same
class as the one obtained by applying dual multiplication. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    (P : GradedAction k G A)

abbrev dual := Rep.of P.rep.dual
abbrev two := Rep.of (P.rep.tprod P.rep).dual
abbrev unary := total P (dual P)
abbrev binary := total P (two P)

def multiply : dual P ⟶ two P :=
  arrow (Module.Dual.transpose (TensorProduct.lift (LinearMap.mul k A))) (by
    intro g f
    apply TensorProduct.ext'
    intro x y
    change f (P.rep g⁻¹ (x*y)) = f (TensorProduct.lift (LinearMap.mul k A)
      ((P.rep.tprod P.rep) g⁻¹ (x ⊗ₜ[k] y)))
    rw [Representation.tprod_apply, map_tmul, TensorProduct.lift.tmul, P.mul]
    rfl)

def pairing : Pair (dual P) (dual P) (two P) where
  bil := TensorProduct.curry (TensorProduct.dualDistrib k A A)
  comm := by
    intro g f h
    apply TensorProduct.ext'
    intro x y
    change TensorProduct.dualDistrib k A A
      (P.rep.dual g f ⊗ₜ[k] P.rep.dual g h) (x ⊗ₜ[k] y) =
      TensorProduct.dualDistrib k A A (f ⊗ₜ[k] h) ((P.rep.tprod P.rep) g⁻¹ (x ⊗ₜ[k] y))
    rw [Representation.tprod_apply, map_tmul, dualDistrib_apply, dualDistrib_apply]
    rfl

variable [FiniteDimensional k A]

abbrev eval₁ : Dual k A ⊗[k] A ≃ₗ[k] End k A := dualTensorHomEquiv k A A

def eval₂ : Dual k (A ⊗[k] A) ⊗[k] A →ₗ[k] A →ₗ[k] A →ₗ[k] A where
  toFun x := TensorProduct.curry (dualTensorHomEquiv k (A ⊗[k] A) A x)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

lemma eval₂_injective : Function.Injective (eval₂ (k := k) (A := A)) := by
  intro x y e
  exact (dualTensorHomEquiv k (A ⊗[k] A) A).injective (TensorProduct.curry_injective e)

lemma eval₂_pure (f : Dual k (A ⊗[k] A)) (x a b : A) :
    eval₂ (f ⊗ₜ[k] x) a b = f (a ⊗ₜ[k] b) • x :=
  dualTensorHomEquiv_tmul f _ _

lemma eval₁_action (g : G) (z : Dual k A ⊗[k] A) (a : A) :
    eval₁ ((P.rep.dual.tprod P.rep) g z) a = P.rep g (eval₁ z (P.rep g⁻¹ a)) := by
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    rw [Representation.tprod_apply, map_tmul, eval₁, dualTensorHomEquiv_tmul,
      dualTensorHomEquiv_tmul, map_smul]
    rfl
  | add z y hz hy => simp only [map_add, LinearMap.add_apply, hz, hy]

lemma eval₂_action (g : G) (z : Dual k (A ⊗[k] A) ⊗[k] A) (a b : A) :
    eval₂ (((P.rep.tprod P.rep).dual.tprod P.rep) g z) a b =
      P.rep g (eval₂ z (P.rep g⁻¹ a) (P.rep g⁻¹ b)) := by
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    rw [Representation.tprod_apply, map_tmul, eval₂_pure, eval₂_pure, map_smul]
    change f ((P.rep.tprod P.rep) g⁻¹ _) • _ = _
    rw [Representation.tprod_apply, map_tmul]
  | add z y hz hy => simp only [map_add, LinearMap.add_apply, hz, hy]

def identity : Fixed (unary P) :=
  ⟨eval₁.symm (LinearMap.id : End k A), by
    intro g
    apply (eval₁ (k := k) (A := A)).injective
    ext x
    rw [show (unary P).ρ = P.rep.dual.tprod P.rep from rfl, eval₁_action,
      LinearEquiv.apply_symm_apply, LinearMap.id_apply, Representation.self_inv_apply]
    rfl⟩

lemma identity_eval (x : A) : eval₁ (identity P).val x = x :=
  DFunLike.congr_fun (LinearEquiv.apply_symm_apply eval₁ (LinearMap.id : End k A)) x

lemma after (z : Dual k A ⊗[k] A) (a b : A) :
    eval₂ ((change P (multiply P)).hom z) a b = eval₁ z (a*b) := by
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    change eval₂ (TensorProduct.map (multiply P).hom.toLinearMap (LinearMap.id : End k A)
      (f ⊗ₜ[k] x)) a b = _
    rw [map_tmul, eval₂_pure, eval₁, dualTensorHomEquiv_tmul]
    rfl
  | add z y hz hy => simp only [map_add, LinearMap.add_apply, hz, hy]

lemma product (z y : Dual k A ⊗[k] A) (a b : A) :
    eval₂ ((pairing P).times z y) a b = eval₁ z a * eval₁ y b := by
  induction z using TensorProduct.inductionOn with
  | add z x hz hx => simp only [map_add, LinearMap.add_apply, add_mul, hz, hx]
  | tmul f x =>
    induction y using TensorProduct.inductionOn with
    | add z y hz hy => simp only [map_add, LinearMap.add_apply, mul_add, hz, hy]
    | tmul g y =>
      rw [Pair.pure, eval₂_pure, eval₁, dualTensorHomEquiv_tmul, dualTensorHomEquiv_tmul]
      change TensorProduct.dualDistrib k A A (f ⊗ₜ[k] g) (a ⊗ₜ[k] b) • (x*y) = _
      rw [dualDistrib_apply, mul_smul, smul_mul_assoc, mul_smul_comm]

theorem identity_product :
    Fixed.map (change P (multiply P)) (identity P) =
      Fixed.map ((pairing P).right P (identity P)) (identity P) := by
  apply Subtype.ext
  apply eval₂_injective (k := k) (A := A)
  ext a b
  change eval₂ ((change P (multiply P)).hom (identity P).val) a b =
    eval₂ ((pairing P).times (identity P).val (identity P).val) a b
  rw [after, product, identity_eval, identity_eval, identity_eval]

end Monodromy.Coefficients
