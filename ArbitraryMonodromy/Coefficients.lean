module

public import ArbitraryMonodromy.Theorems
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

/-!
Standard coefficient operations. A coefficient system is a representation M,
and a whole column uses M ⊗ A. A pairing of coefficient systems acts on these
columns by its tensor product with algebra multiplication.
-/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct
universe u v
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    (P : GradedAction k G A) {M N R : Rep.{u} k G}

def arrow (f : M →ₗ[k] N) (h : ∀ g x, f (M.ρ g x) = N.ρ g (f x)) : M ⟶ N :=
  Rep.ofHom (f.intertwiningMap_of_isIntertwiningMap M.ρ N.ρ h)

lemma arrow_ext {f g : M ⟶ N} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  apply Rep.hom_ext
  ext x
  exact h x

def Fixed (M : Rep.{u} k G) := {x : M // ∀ g, M.ρ g x = x}

def Fixed.map (f : M ⟶ N) (x : Fixed M) : Fixed N :=
  ⟨f.hom x.val, fun g => (Rep.hom_comm_apply f g x.val).symm.trans (congrArg _ (x.property g))⟩

abbrev total (M : Rep.{u} k G) := Rep.of (M.ρ.tprod P.rep)

def change (f : M ⟶ N) : total P M ⟶ total P N :=
  arrow (TensorProduct.map f.hom.toLinearMap (LinearMap.id : A →ₗ[k] A)) (by
    intro g x
    change M ⊗[k] A at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a =>
      change TensorProduct.map _ _ ((M.ρ.tprod P.rep) g _) = (N.ρ.tprod P.rep) g _
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [show f.hom.toLinearMap (M.ρ g m) = N.ρ g (f.hom.toLinearMap m) from
        Rep.hom_comm_apply f g m])

def output (M : Rep.{u} k G) (f : A →ₗ[k] A)
    (h : ∀ g x, f (P.rep g x) = P.rep g (f x)) : total P M ⟶ total P M :=
  arrow (TensorProduct.map (LinearMap.id : M →ₗ[k] M) f) (by
    intro g x
    change M ⊗[k] A at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a =>
      change TensorProduct.map _ _ ((M.ρ.tprod P.rep) g _) = (M.ρ.tprod P.rep) g _
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.id_apply, h])

structure Pair (M N R : Rep.{u} k G) where
  bil : M →ₗ[k] N →ₗ[k] R
  comm : ∀ g x y, bil (M.ρ g x) (N.ρ g y) = R.ρ g (bil x y)

namespace Pair
variable (B : Pair M N R)

def times : M ⊗[k] A →ₗ[k] N ⊗[k] A →ₗ[k] R ⊗[k] A :=
  TensorProduct.map₂ B.bil (LinearMap.mul k A)

lemma pure (m : M) (n : N) (x y : A) :
    B.times (m ⊗ₜ[k] x) (n ⊗ₜ[k] y) = (B.bil m n) ⊗ₜ[k] (x*y) := rfl

lemma equivariant (g : G) (x : M ⊗[k] A) (y : N ⊗[k] A) :
    B.times ((M.ρ.tprod P.rep) g x) ((N.ρ.tprod P.rep) g y) =
      (R.ρ.tprod P.rep) g (B.times x y) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul m a =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul n b =>
      rw [Representation.tprod_apply, Representation.tprod_apply, Representation.tprod_apply,
        map_tmul, map_tmul, B.pure, B.pure, map_tmul, B.comm, P.mul]

def right (y : Fixed (total P N)) : total P M ⟶ total P R :=
  arrow (B.times.flip y.val) (by
    intro g x
    have e := B.equivariant P g x y.val
    rw [show (N.ρ.tprod P.rep) g y.val = y.val from y.property g] at e
    exact e)

def left (x : Fixed (total P M)) : total P N ⟶ total P R :=
  arrow (B.times x.val) (by
    intro g y
    have e := B.equivariant P g x.val y
    rw [show (M.ρ.tprod P.rep) g x.val = x.val from x.property g] at e
    exact e)

end Pair
end Monodromy.Coefficients
