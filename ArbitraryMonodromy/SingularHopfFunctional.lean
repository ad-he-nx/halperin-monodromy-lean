module

public import ArbitraryMonodromy.SingularHopfAdd
public import ArbitraryMonodromy.DescendRationalHurewicz

@[expose] public section

/-! The rational homotopy comparison as a linear map on the
indecomposables of the canonical minimal model, defined in every
degree, with no finiteness assumption. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Sphere Singular.Hurewicz
open scoped Topology TensorProduct

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)

def values (v : (minimalForms X).Q (n+2)) : π_ (n+2) X x → ℚ :=
  Quotient.lift (fun p : ↥(GenLoop (Fin (n+2)) X x) =>
    orientation n (operation (sphere_low n) (sphereMap p) v))
    (fun p q h => congrArg (orientation n) (LinearMap.congr_fun
      (homotopic (sphere_low n) (sphereMap_homotopic p q h)) v))

lemma values_one (v : (minimalForms X).Q (n+2)) : values x n v 1 = 0 := by
  change orientation n (operation (sphere_low n)
    (sphereMap (x := x) (n := n) GenLoop.const) v) = 0
  rw [sphereMap_const,constant,map_zero]

lemma values_mul (v : (minimalForms X).Q (n+2)) (a b : π_ (n+2) X x) :
    values x n v (a*b) = values x n v a + values x n v b := by
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := b
  refine (congrArg (values x n v) (HomotopyGroup.mul_spec (i := 0) (p := p) (q := q))).trans ?_
  exact (congrArg (orientation n) (additive q p v)).trans
    ((map_add _ _ _).trans (add_comm _ _))

def integral : (minimalForms X).Q (n+2) →ₗ[ℚ] (Additive (π_ (n+2) X x) →+ ℚ) where
  toFun v := {
    toFun a := values x n v a.toMul
    map_zero' := values_one x n v
    map_add' a b := values_mul x n v a.toMul b.toMul
  }
  map_add' v w := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toMul
    change values x n (v+w) a.toMul = values x n v a.toMul + values x n w a.toMul
    rw [←hp]
    exact (congrArg (orientation n) (map_add
      (operation (sphere_low n) (sphereMap p)) v w)).trans (map_add _ _ _)
  map_smul' c v := by
    apply AddMonoidHom.ext
    intro a
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toMul
    change values x n (c • v) a.toMul = c • values x n v a.toMul
    rw [←hp]
    exact (congrArg (orientation n) (map_smul
      (operation (sphere_low n) (sphereMap p)) c v)).trans (map_smul _ _ _)

def pairing : (minimalForms X).Q (n+2) →ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (rationalDual x n).toLinearMap.comp (integral x n)

theorem pairing_apply (v : (minimalForms X).Q (n+2)) (p : ↥(GenLoop (Fin (n+2)) X x)) :
    pairing x n v (1 ⊗ₜ[ℤ] Additive.ofMul (⟦p⟧ : π_ (n+2) X x)) =
      orientation n (operation (sphere_low n) (sphereMap p) v) :=
  rationalDual_one x n (integral x n v) _

/-- Injectivity of the comparison is equivalent to geometric
detection of each nonzero indecomposable by some based sphere. -/
theorem injective_iff :
    Function.Injective (pairing x n) ↔
      ∀ v : (minimalForms X).Q (n+2), v ≠ 0 →
        ∃ f : C(S n,X), f (pt n) = x ∧ operation (sphere_low n) f v ≠ 0 := by
  constructor
  · intro h v hv
    by_contra! hz
    apply hv
    apply h
    rw [map_zero]
    rw [← map_zero (rationalDual x n)]
    change rationalDual x n (integral x n v) = rationalDual x n 0
    apply congrArg (rationalDual x n)
    apply AddMonoidHom.ext
    intro a
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toMul
    change values x n v a.toMul = 0
    rw [← hp]
    exact (congrArg (orientation n) (hz (sphereMap p) (sphereMap_pt p))).trans (map_zero _)
  · intro h
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra he
    obtain ⟨f,hf,hz⟩ := h v he
    obtain ⟨p,hp⟩ := (basedEquiv x n).surjective ⟨f,hf⟩
    have e : sphereMap p = f := congrArg Subtype.val hp
    apply hz
    apply (orientation n).injective
    rw [← e,← pairing_apply,hv,map_zero]
    rfl

end Monodromy.PL.Hopf
