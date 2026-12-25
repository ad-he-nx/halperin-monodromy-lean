module

public import ArbitraryMonodromy.Transcendental

@[expose] public section

/-! An algebraic substitute for integration of logarithmic derivatives.
This tests finite range on all points, including singular ones. -/

namespace Monodromy.Torus
open Polynomial
open scoped nonZeroDivisors
universe u v
variable {k : Type u} [Field k] {G : Type v}

lemma infinite_transcendental {f : G → k} (h : (Set.range f).Infinite) : Transcendental k f := by
  classical
  rintro ⟨p,hp,e⟩
  apply h
  apply p.roots.toFinset.finite_toSet.subset
  rintro _ ⟨g,rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  have he := aeval_algHom_apply (Pi.evalAlgHom k (fun _ : G => k) g) f p
  rw [e,map_zero,Pi.evalAlgHom_apply,aeval_def,Algebra.algebraMap_self,eval₂_id] at he
  exact he

theorem finite_range [CharZero k] {f : G → k}
    (h : ∀ (K : Type (max u v)) [Field K] [Algebra k K] (φ : (G → k) →ₐ[k] K)
      (D : Derivation k K K), D (φ f) = 0) : (Set.range f).Finite := by
  by_contra hinf
  have tr := infinite_transcendental (f := f) hinf
  let S := (nonZeroDivisors k[X]).map (aeval f).toMonoidHom
  have dis : Disjoint ((⊥ : Ideal (G → k)) : Set (G → k)) (S : Set (G → k)) := by
    apply Set.disjoint_left.mpr
    rintro a ha ⟨p,hp,rfl⟩
    exact tr ⟨p,mem_nonZeroDivisors_iff_ne_zero.mp hp,Ideal.mem_bot.mp ha⟩
  obtain ⟨m,hm,_,hm'⟩ := Ideal.exists_le_prime_disjoint ⊥ S dis
  let R := (G → k) ⧸ m
  let K := FractionRing R
  let φ : (G → k) →ₐ[k] K := (IsScalarTower.toAlgHom k R K).comp (Ideal.Quotient.mkₐ k m)
  have he : Transcendental k (φ f) := by
    rintro ⟨p,hp,e⟩
    rw [aeval_algHom_apply] at e
    have H : aeval f p ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp e)
    exact Set.disjoint_left.mp hm' H ⟨p,mem_nonZeroDivisors_iff_ne_zero.mpr hp,rfl⟩
  obtain ⟨D,hD⟩ := differentiate he
  exact one_ne_zero (hD.symm.trans (h K φ D))

end Monodromy.Torus
