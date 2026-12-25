module

public import ArbitraryMonodromy.DescendSpherePairing

@[expose] public section

/-! Rational degree and a distinguished generator of the rational
homotopy of the sphere in its own dimension. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Hurewicz Singular.Sphere DGA Module
open scoped Topology TensorProduct

attribute [local instance] sphere_simple

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)

theorem evaluation_exists (a : Singular.H ℚ X (n+2)) :
    ∃ φ : Module.Dual ℚ (rationalGroup x n), ∀ p : ↥(GenLoop (Fin (n+2)) X x),
      φ (1 ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : π_ (n+2) X x)) =
        orientation n (mapH ℚ (sphereMap p) _ a) := by
  obtain ⟨z,hz⟩ := (minimalForms X).onto _ ((minimalH X (n+2)).symm a)
  refine ⟨pairing x n (((minimalForms X).decomposable (n+2)).mkQ z.val),?_⟩
  intro p
  rw [pairing_apply,operation_closed,hz,LinearEquiv.apply_symm_apply]

def degree (f : C(S n,S n)) := orientation n (mapH ℚ f _ ((orientation n).symm 1))

lemma degree_id : degree n (ContinuousMap.id _) = 1 := by
  rw [degree,mapH,induce_id,LinearMap.id_apply,LinearEquiv.apply_symm_apply]

def fundamental : rationalGroup (pt n) n :=
  1 ⊗ₜ[ℤ] Additive.ofMul (⟦selfLoop n⟧ : π_ (n+2) (S n) (pt n))

def degreeMap : Module.Dual ℚ (rationalGroup (pt n) n) :=
  (evaluation_exists (pt n) n ((orientation n).symm 1)).choose

lemma degreeMap_apply (p : ↥(GenLoop (Fin (n+2)) (S n) (pt n))) :
    degreeMap n (1 ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : π_ (n+2) (S n) (pt n))) =
      degree n (sphereMap p) :=
  (evaluation_exists (pt n) n ((orientation n).symm 1)).choose_spec p

theorem fundamental_degree : degreeMap n (fundamental n) = 1 := by
  rw [fundamental,degreeMap_apply,sphereMap_self,degree_id]

theorem fundamental_ne : fundamental n ≠ 0 := by
  intro h
  have e := fundamental_degree n
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem degree_bijective : Function.Bijective (degreeMap n) := by
  have := (sphere_group n).1
  have hs : Function.Surjective (degreeMap n) := by
    intro c
    exact ⟨c • fundamental n,by rw [map_smul,fundamental_degree,smul_eq_mul,_root_.mul_one]⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((sphere_group n).2.trans (finrank_self ℚ).symm)).mpr hs,hs⟩

def degreeEquiv := LinearEquiv.ofBijective _ (degree_bijective n)

theorem degree_formula (p : ↥(GenLoop (Fin (n+2)) (S n) (pt n))) :
    (1 ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : π_ (n+2) (S n) (pt n)) : rationalGroup (pt n) n) =
      degree n (sphereMap p) • fundamental n := by
  apply (degree_bijective n).1
  rw [degreeMap_apply,map_smul,fundamental_degree,smul_eq_mul,_root_.mul_one]

end Monodromy.PL.Hopf
