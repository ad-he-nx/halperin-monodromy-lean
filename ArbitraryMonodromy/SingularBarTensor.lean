module

public import ArbitraryMonodromy.SingularJet
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.TensorProduct.Basic

@[expose] public section

/-! The graded tensor product and its universal linear property,
with one summand for each bidegree of the given total degree. -/

noncomputable section
namespace Monodromy.PL.Bar.Tensor
open scoped DirectSum TensorProduct

variable (A B : DGA ℚ) {i j l p q r n m : ℕ}

abbrev Idx (n : ℕ) := {ij : ℕ × ℕ // ij.1 + ij.2 = n}
abbrev Piece (s : Idx n) := A.obj s.val.1 ⊗[ℚ] B.obj s.val.2
abbrev Space (n : ℕ) := ⨁ s : Idx n, Piece A B s
abbrev put (s : Idx n) : Piece A B s →ₗ[ℚ] Space A B n :=
  DirectSum.lof ℚ _ (fun s => Piece A B s) s

def pair (e : i+j=n) : A.obj i →ₗ[ℚ] B.obj j →ₗ[ℚ] Space A B n :=
  LinearMap.mk₂ ℚ (fun x y => put A B ⟨(i,j),e⟩ (x ⊗ₜ[ℚ] y))
    (fun _ _ _ => by rw [TensorProduct.add_tmul,map_add])
    (fun _ _ _ => by rw [TensorProduct.smul_tmul,TensorProduct.tmul_smul,map_smul])
    (fun _ _ _ => by rw [TensorProduct.tmul_add,map_add])
    (fun _ _ _ => by rw [TensorProduct.tmul_smul,map_smul])

lemma pair_apply (e : i+j=n) (x : A.obj i) (y : B.obj j) :
    pair A B e x y = put A B ⟨(i,j),e⟩ (x ⊗ₜ[ℚ] y) := rfl

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def lift (f : ∀ i j, i+j=n → A.obj i →ₗ[ℚ] B.obj j →ₗ[ℚ] V) :
    Space A B n →ₗ[ℚ] V :=
  DirectSum.toModule ℚ _ _ fun s : Idx n => TensorProduct.lift (f _ _ s.property)

lemma lift_pair (f : ∀ i j, i+j=n → A.obj i →ₗ[ℚ] B.obj j →ₗ[ℚ] V)
    (e : i+j=n) (x : A.obj i) (y : B.obj j) : lift A B f (pair A B e x y) = f i j e x y := by
  rw [lift,pair_apply,put,DirectSum.toModule_lof]
  rfl

lemma induction (x : Space A B n) {motive : Space A B n → Prop}
    (zero : motive 0)
    (atom : ∀ i j e a b, motive (pair A B (i:=i) (j:=j) e a b))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x := by
  refine DirectSum.induction_on x zero ?_ add
  intro s z
  change motive (put A B s z)
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact atom _ _ s.property a b
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

lemma ext {f g : Space A B n →ₗ[ℚ] V}
    (h : ∀ i j e a b, f (pair A B (i:=i) (j:=j) e a b) = g (pair A B e a b)) : f = g := by
  apply LinearMap.ext
  intro x
  induction x using induction A B with
  | zero => rw [map_zero,map_zero]
  | atom i j e a b => exact h i j e a b
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end Monodromy.PL.Bar.Tensor
