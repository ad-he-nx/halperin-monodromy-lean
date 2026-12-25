module

public import ArbitraryMonodromy.Pell
public import Mathlib.Tactic.Module

@[expose] public section

/-! Equivariant contraction for an arbitrary bilinear input, including inputs
which are not known to be in the image of the Leibniz defect. -/

noncomputable section
namespace Monodromy.Pell

abbrev Bil (W : Type) [AddCommGroup W] [Module ℚ W] := V →ₗ[ℚ] V →ₗ[ℚ] W

variable {W : Type} [AddCommGroup W] [Module ℚ W]

def contract : Bil W →ₗ[ℚ] W where
  toFun B := B e e - (1/2 : ℚ) • B f f
  map_add' B C := by simp; abel
  map_smul' c B := by simp only [LinearMap.smul_apply, RingHom.id_apply]; module

lemma contract_apply (B : Bil W) : contract B = B e e - (1/2 : ℚ) • B f f := rfl

lemma inv_e : ρ gen⁻¹ e = (3 : ℚ) • e - (2 : ℚ) • f := by
  rw [inv_gen_apply]
  change ((3 : ℚ)*1 - 4*0, -2*1 + 3*0) = _
  norm_num [e, f]

lemma inv_f : ρ gen⁻¹ f = (-4 : ℚ) • e + (3 : ℚ) • f := by
  rw [inv_gen_apply]
  change ((3 : ℚ)*0 - 4*1, -2*0 + 3*1) = _
  norm_num [e, f]

theorem contract_equivariant (σ : Representation ℚ Z W) (a : Z) (B : Bil W) :
    contract (ρ.linHom (ρ.linHom σ) a B) = σ a (contract B) := by
  refine intertwines _ _ contract ?_ a B
  intro D
  rw [contract_apply, contract_apply]
  change σ gen (D (ρ gen⁻¹ e) (ρ gen⁻¹ e)) -
    (1/2 : ℚ) • σ gen (D (ρ gen⁻¹ f) (ρ gen⁻¹ f)) = _
  rw [← map_smul, ← map_sub]
  apply congrArg (σ gen)
  rw [inv_e, inv_f]
  simp only [map_sub, map_add, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

def trivial : Representation ℚ Z ℚ := Representation.trivial ..

lemma move_Q (a : Z) (x y : V) : Q (ρ a x) y = Q x (ρ a⁻¹ y) := by
  have h := isometry a x (ρ a⁻¹ y)
  rwa [Representation.self_inv_apply] at h

lemma sharp_equivariant (a : Z) (l : V →ₗ[ℚ] ℚ) :
    sharp ((ρ.linHom trivial) a l) = ρ a (sharp l) := by
  have he : (ρ.linHom trivial) a l = Q (ρ a (sharp l)) := by
    apply LinearMap.ext
    intro x
    rw [move_Q, Q_sharp]
    rfl
  rw [he, sharp_Q]

end Monodromy.Pell
