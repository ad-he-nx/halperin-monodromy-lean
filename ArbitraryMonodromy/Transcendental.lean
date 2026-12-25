module

public import ArbitraryMonodromy.Theorems
public import Mathlib.RingTheory.Smooth.Field

@[expose] public section

/-! A function with infinite range can be detected by differentiating
a suitable field-valued point of the ring of all functions. -/

noncomputable section
namespace Monodromy.Torus
open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
universe u v
variable {k : Type u} [Field k] [CharZero k]

lemma differentiate {K : Type*} [Field K] [Algebra k K] {x : K} (h : Transcendental k x) :
    ∃ D : Derivation k K K, D x = 1 := by
  classical
  have hi : AlgebraicIndepOn k id {x} :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set K))).mpr h
  obtain ⟨s,hsub,hs⟩ := exists_isTranscendenceBasis_superset hi
  let i : s := ⟨x,hsub rfl⟩
  let v : s → K := Subtype.val
  let O := Algebra.adjoin k (Set.range v)
  let F := IntermediateField.adjoin k (Set.range v)
  let e : GradedIso (fun _ => (⊤ : Submodule k (MvPolynomial s k)))
      (fun _ => (⊤ : Submodule k O)) := ⟨hs.1.aevalEquiv, fun _ _ => Iff.rfl⟩
  let d := e.deriv (pderiv i)
  have he : algebraMap O K (e.alg (X i)) = x := by
    change aeval v (X i) = x
    rw [aeval_X]
  have hd : d (e.alg (X i)) = 1 := by
    change e.alg (pderiv i (e.alg.symm _)) = _
    rw [AlgEquiv.symm_apply_apply,pderiv_X_self,map_one]
  have : Algebra.IsAlgebraic F K := hs.isAlgebraic_field
  obtain ⟨E,hE⟩ := Tangent.extend_fraction F K (d.restrictScalars ℤ)
  have hz (c : k) : E (algebraMap k K c) = 0 := by
    rw [IsScalarTower.algebraMap_apply k O K,hE,Derivation.restrictScalars_apply,
      Derivation.map_algebraMap,map_zero]
  let L : K →ₗ[k] K := {
    toFun := E
    map_add' := map_add E
    map_smul' := fun c y => by
      change E (c • y) = c • E y
      rw [Algebra.smul_def,Derivation.leibniz,hz,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def]
  }
  refine ⟨Derivation.mk' L E.leibniz, ?_⟩
  change E x = 1
  rw [← he,hE,Derivation.restrictScalars_apply,hd,map_one]

end Monodromy.Torus
