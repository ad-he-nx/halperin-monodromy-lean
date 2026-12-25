module

public import ArbitraryMonodromy.Factor

@[expose] public section

/-! Recombining all field factors of a finite reduced algebra. The product
of their monic equations is an equation on the algebra itself. -/

namespace Monodromy.Parameters
open Filter Polynomial Module
variable {O U : Type*} [CommRing O] [CommRing U] [IsReduced U] [Algebra O U]

lemma integral_of_components [IsArtinianRing U] (z : U)
    (h : ∀ m : MaximalSpectrum U, IsIntegral O (Ideal.Quotient.mk m.asIdeal z)) :
    IsIntegral O z := by
  classical
  let := Fintype.ofFinite (MaximalSpectrum U)
  choose f hf he using h
  refine ⟨∏ m, f m, monic_prod_of_monic _ _ (fun m _ => hf m), ?_⟩
  rw [← aeval_def]
  apply (IsArtinianRing.equivPi U).injective
  ext m
  rw [map_zero, Pi.zero_apply, IsArtinianRing.equivPi_apply]
  change ((Ideal.Quotient.mkₐ O m.asIdeal).comp (aeval z)) _ = _
  rw [← aeval_algHom, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ m) (he m)

/-- The t-divisibility exponent can be chosen simultaneously on all components. -/
lemma combine_factors [IsArtinianRing U] {x t : U} (unit : IsUnit t)
    (h : ∀ m : MaximalSpectrum U, ∀ᶠ n : ℕ in atTop, ∃ z,
      Ideal.Quotient.mk m.asIdeal x ^ n = Ideal.Quotient.mk m.asIdeal t * z ∧ IsIntegral O z) :
    ∃ (n : ℕ) (z : U), 0 < n ∧ x ^ n = t * z ∧ IsIntegral O z := by
  obtain ⟨n,hn,all⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr h)).exists
  obtain ⟨u,hu⟩ := unit.exists_right_inv
  have e : x ^ n = t * (u * x ^ n) := by rw [← mul_assoc, hu, one_mul]
  refine ⟨n,_,hn,e,integral_of_components _ ?_⟩
  intro m
  obtain ⟨z,hz,hint⟩ := all m
  have he : Ideal.Quotient.mk m.asIdeal (u * x ^ n) = z := by
    apply (unit.map (Ideal.Quotient.mk m.asIdeal)).mul_right_inj.mp
    rw [← map_mul, ← e, map_pow, hz]
  rwa [he]

universe u
variable {ι : Type*} [Fintype ι] {k R : Type u} [Field k] [CommRing R] [IsDomain R]
    {β : Type*} [Fintype β] [IsDomain O] {F : Type*} [Field F]
    [Algebra R[X] O] [IsLocalization.AtPrime O (line R)]
    [Algebra O F] [IsFractionRing O F] [Algebra F U] [IsScalarTower O F U]
    [FiniteDimensional F U]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {w : ι → ℤ}
    {h b : MvPolynomial ι k} {r : List (MvPolynomial ι k)}
    {s : R →+* MvPolynomial ι k} {v : β → MvPolynomial ι k}
    {p : ℕ} [CharP k p] [CharP F p]

theorem reduced_estimate (A : Parametrized w J (h :: r) v (adjoin s h))
    (B : Parametrized w (cut J h) r v s)
    (small : finrank F U < p) (q : S →+* U)
    (map : ∀ a, q (adjoin s h a) = algebraMap O U (algebraMap R[X] O a))
    (ker : ∀ a ∈ J, q a = 0) (unit : IsUnit (q h))
    {m : ℕ} (a : Fin m → S) (da : ∀ i, q (a i) = 0) (hb : b ∈ (cut J h).radical)
    (c : Chart.Terms m r.length → U)
    (eq : ∀ i, grad q b i = ∑ l, c l * grad q (Chart.rows h a r.get l) i)
    (j : Fin r.length) :
    ∃ (n : ℕ) (z : U), 0 < n ∧ c (some (.inr j)) ^ n = q h * z ∧ IsIntegral O z := by
  have : IsArtinianRing U := IsArtinianRing.of_finite F U
  apply combine_factors unit
  intro M
  let K := U ⧸ M.asIdeal
  let : Field K := Ideal.Quotient.field M.asIdeal
  let res := Ideal.Quotient.mk M.asIdeal
  have sur : Function.Surjective (Ideal.Quotient.mkₐ F M.asIdeal).toLinearMap :=
    Ideal.Quotient.mkₐ_surjective F _
  have : FiniteDimensional F K := Module.Finite.of_surjective _ sur
  have bound : finrank F K < p := (LinearMap.finrank_le_finrank_of_surjective sur).trans_lt small
  apply factor_estimate (O := O) A B bound (res.comp q) _ _ a _ hb (res ∘ c) _ j
  · intro y
    rw [RingHom.comp_apply, map]
    exact Ideal.Quotient.mk_algebraMap O M.asIdeal _
  · intro y hy
    rw [RingHom.comp_apply, ker _ hy, map_zero]
  · intro l
    rw [RingHom.comp_apply, da, map_zero]
  · intro l
    simpa only [grad, RingHom.comp_apply, Function.comp_apply, map_sum, map_mul] using
      congrArg res (eq l)

end Monodromy.Parameters
