module

public import ArbitraryMonodromy.Identity

@[expose] public section

/-! The horizontal recovery formula for every representation, including
infinite-dimensional coefficients. Only the fibre must be finite-dimensional. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    (P : GradedAction k G A) (M : Rep.{u} k G)

lemma preserves_one (g : G) : P.rep g 1 = 1 := by
  have e := P.mul g 1 (P.rep g⁻¹ 1)
  rwa [one_mul, P.rep.self_inv_apply, mul_one, eq_comm] at e

def insert (M : Rep.{u} k G) : M ⟶ total P M :=
  arrow ((TensorProduct.mk k M A).flip 1) (by
    intro g x
    change M.ρ g x ⊗ₜ[k] (1 : A) = (M.ρ.tprod P.rep) g (x ⊗ₜ[k] 1)
    rw [Representation.tprod_apply, map_tmul, preserves_one])

def contract : M ⊗[k] A →ₗ[k] Dual k A →ₗ[k] M :=
  (LinearMap.lTensorHom M (N := A) (P := k) |>.compr₂ (TensorProduct.rid k M).toLinearMap).flip

lemma contract_pure (x : M) (a : A) (f : Dual k A) :
    contract M (x ⊗ₜ[k] a) f = f a • x :=
  TensorProduct.rid_tmul x (f a)

def evaluation : Pair (total P M) (dual P) M where
  bil := contract M
  comm := by
    intro g x f
    change M ⊗[k] A at x
    change contract M ((M.ρ.tprod P.rep) g x) (P.rep.dual g f) = _
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x a =>
      rw [Representation.tprod_apply, map_tmul, contract_pure, contract_pure, map_smul]
      change f (P.rep g⁻¹ (P.rep g a)) • _ = _
      rw [P.rep.inv_self_apply]

variable [FiniteDimensional k A]

lemma evaluate_tensor (x : M) (a : A) (u : Dual k A ⊗[k] A) :
    (evaluation P M).times ((x ⊗ₜ[k] a) ⊗ₜ[k] (1 : A)) u = x ⊗ₜ[k] eval₁ u a := by
  induction u using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, LinearMap.add_apply, tmul_add, hy, hz]
  | tmul f b =>
    rw [Pair.pure, one_mul, eval₁, dualTensorHomEquiv_tmul]
    change contract M (x ⊗ₜ[k] a) f ⊗ₜ[k] b = _
    rw [contract_pure, tmul_smul, smul_tmul']

theorem recover :
    insert P (total P M) ≫ (evaluation P M).right P (identity P) = 𝟙 (total P M) := by
  apply arrow_ext
  intro x
  change M ⊗[k] A at x
  change (evaluation P M).times (x ⊗ₜ[k] (1 : A)) (identity P).val = x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]
  | tmul x a => rw [evaluate_tensor, identity_eval]

end Monodromy.Coefficients
