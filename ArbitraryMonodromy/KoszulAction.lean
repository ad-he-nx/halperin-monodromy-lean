module

public import ArbitraryMonodromy.Koszul

@[expose] public section

/-! The Pell matrix lifts to an automorphism of the two-equation
Koszul complex. The induced map on the augmentation is the computed
infinite-order action on the cup algebra. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

namespace Koszul
open Cup

lemma substitute_form (g : Z) (v : V) :
    substitute g (form v) = form (ρ g v) := by
  have he : ρ g v = v.1 • ρ g e + v.2 • ρ g f := by
    conv => lhs; rw [coords v,map_add,map_smul,map_smul]
  rw [he]
  simp [substitute,form,vectors]
  ring

lemma substitute_inverse (g : Z) (a : S) :
    substitute g (substitute g⁻¹ a) = a := by
  have eq : (substitute g).comp (substitute g⁻¹) = AlgHom.id ℚ S := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show substitute g⁻¹ (X i) = form (ρ g⁻¹ (vectors i)) from aeval_X _ _,
      substitute_form,Representation.self_inv_apply,AlgHom.id_apply]
    cases i <;> simp [form,vectors,e,f]
  exact DFunLike.congr_fun eq a

def sigma : S ≃ₐ[ℚ] S :=
  AlgEquiv.ofAlgHom (substitute gen) (substitute gen⁻¹)
    (AlgHom.ext (substitute_inverse gen))
    (AlgHom.ext (fun x => by
      change substitute gen⁻¹ (substitute gen x) = x
      simpa only [inv_inv] using substitute_inverse gen⁻¹ x))

lemma map_x : sigma (X false) = 3 * X false + 2 * X true := by
  rw [show sigma (X false) = form (ρ gen e) from aeval_X _ _]
  rw [gen_apply,M_apply]
  norm_num [form,e]
  rw [map_ofNat,map_ofNat]

lemma map_y : sigma (X true) = 4 * X false + 3 * X true := by
  rw [show sigma (X true) = form (ρ gen f) from aeval_X _ _]
  rw [gen_apply,M_apply]
  norm_num [form,f]
  rw [map_ofNat,map_ofNat]

lemma first_quadric : sigma rel₁ = 17 * rel₁ + 6 * rel₂ := by
  rw [rel₁,map_mul,map_x,map_y,rel₂,map_ofNat]
  ring

lemma second_quadric : sigma rel₂ = 48 * rel₁ + 17 * rel₂ := by
  rw [rel₂,map_ofNat,map_add,map_mul,map_pow,map_pow,map_x,map_y,map_ofNat,rel₁]
  ring

def lift : (S × S) ≃ₗ[ℚ] (S × S) where
  toFun p := (17*sigma p.1 + 48*sigma p.2,6*sigma p.1 + 17*sigma p.2)
  invFun p := (17*sigma.symm p.1 - 48*sigma.symm p.2,-6*sigma.symm p.1 + 17*sigma.symm p.2)
  left_inv p := by
    apply Prod.ext <;> simp only [map_add,map_mul,map_ofNat,AlgEquiv.symm_apply_apply] <;> ring
  right_inv p := by
    apply Prod.ext <;> simp only [map_add,map_sub,map_neg,map_mul,map_ofNat,
      AlgEquiv.apply_symm_apply] <;> ring
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add] <;> ring
  map_smul' c p := by
    apply Prod.ext <;> simp [smul_add]

lemma lift_apply (p : S × S) :
    lift p = (17*sigma p.1 + 48*sigma p.2,6*sigma p.1 + 17*sigma p.2) := rfl

theorem commute_first (p : S × S) : first (lift p) = sigma (first p) := by
  simp only [first_apply,lift_apply,map_add,map_mul,first_quadric,second_quadric]
  ring

theorem commute_second (a : S) : second (sigma a) = lift (second a) := by
  rw [lift_apply,second_apply,second_apply]
  apply Prod.ext <;> simp only [map_neg,map_mul,first_quadric,second_quadric] <;> ring

theorem commute_eval (a : S) : evaluate (sigma a) = action gen (evaluate a) :=
  substitute_eval gen a

end Koszul
end Monodromy.Pell
