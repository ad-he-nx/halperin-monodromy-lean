module

public import ArbitraryMonodromy.Normalization
public import ArbitraryMonodromy.Line

@[expose] public section

/-! The tangent estimate on a field factor. An integral x vanishing
above the parameter has a derivative with the same property. Formulating
this for all sufficiently large powers makes it easy to combine the field
factors of a reduced algebra. -/

namespace Monodromy.Tangent
open Filter Module
open scoped nonZeroDivisors
variable {O F K : Type*} [CommRing O] [IsDomain O] [Field F] [Field K]
    [Algebra O F] [IsFractionRing O F] [Algebra O K] [Algebra F K] [IsScalarTower O F K]
    [FiniteDimensional F K] {p : ℕ} {t : O}
    {d : Derivation ℤ O O} {D : Derivation ℤ K K}

omit [IsDomain O] in
lemma stable_radical {N : Type*} [CommRing N] [Algebra O N]
    (H : Fibre O (algebraMap O N t) p) (E : Derivation ℤ N N)
    (dt : E (algebraMap O N t) = 0) (x : N) {r : ℕ} (hx : algebraMap O N t ∣ x ^ r) :
    ∀ᶠ n : ℕ in atTop, algebraMap O N t ∣ E x ^ n := by
  let I := Ideal.span {algebraMap O N t}
  have h : E x ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro m hm
    have ht := hm.1 (Ideal.subset_span (Set.mem_singleton _))
    exact stable H E dt hm.2 ht (hm.2.mem_of_pow_mem r (m.mem_of_dvd hx ht))
  obtain ⟨n, hn⟩ := h
  filter_upwards [eventually_ge_atTop n] with i hi
  exact dvd_trans (Ideal.mem_span_singleton.mp hn) (pow_dvd_pow _ hi)

theorem vanish [IsPrincipalIdealRing O] [CharP F p]
    (small : finrank F K < p) (tne : t ≠ 0)
    (loc : ∀ a : O, t ∣ a ∨ IsUnit a)
    (clears : ∀ a : O, a ≠ 0 → ∃ n : ℕ, a ∣ t ^ n)
    (tame : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : O))
    (dt : d t = 0) (hd : ∀ a, D (algebraMap O K a) = algebraMap O K (d a))
    {x y : K} (hx : IsIntegral O x) (hy : IsIntegral O y)
    {r : ℕ} (eq : x^r = algebraMap O K t * y) :
    ∀ᶠ n : ℕ in atTop, ∃ z, D x ^ n = algebraMap O K t * z ∧ IsIntegral O z := by
  let N := integralClosure O K
  have : Algebra.IsSeparable F K :=
    Algebra.IsSeparable.of_isIntegral_of_finrank_lt F (by rwa [ringChar.eq F p])
  have : Algebra.IsAlgebraic O F := IsLocalization.isAlgebraic F O⁰
  have : Algebra.IsAlgebraic O K := Algebra.IsAlgebraic.trans O F K
  have : Module.IsTorsionFree O K := Module.IsTorsionFree.trans_faithfulSMul O F K
  have : IsNoetherian O N := IsIntegralClosure.isNoetherian O F K N
  have : Module.Finite O N := IsIntegralClosure.finite O F K N
  have : Module.Free O N := IsIntegralClosure.module_free O F K N
  have ne : algebraMap O K t ≠ 0 :=
    (map_ne_zero_iff _ (Module.isTorsionFree_iff_algebraMap_injective.mp inferInstance)).mpr tne
  have H : Fibre O (algebraMap O N t) p := by
    constructor
    · intro a
      exact (loc a).imp (map_dvd _) (fun h => h.map _)
    · intro a
      refine ⟨_, minpoly.monic (IsIntegralClosure.isIntegral O K a), ?_, minpoly.aeval O a⟩
      apply (minpoly.natDegree_le a).trans_lt
      rwa [IsIntegralClosure.rank O F K N]
    · intro i hi h
      simpa only [map_natCast] using (tame i hi h).map (algebraMap O N)
  obtain ⟨E, hE, compat⟩ := normalize H ne clears dt hd
  obtain ⟨a,rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := N)).mp hx
  obtain ⟨b,rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := N)).mp hy
  have div : algebraMap O N t ∣ a^r := by
    refine ⟨b, IsIntegralClosure.algebraMap_injective N O K ?_⟩
    rw [map_pow, eq, map_mul, ← IsScalarTower.algebraMap_apply O N K]
  filter_upwards [stable_radical H E hE a div] with n hn
  obtain ⟨z,hz⟩ := hn
  refine ⟨_, ?_, (IsIntegralClosure.isIntegral_iff (A := N)).mpr ⟨z,rfl⟩⟩
  rw [← compat, ← map_pow, hz, map_mul, ← IsScalarTower.algebraMap_apply O N K]

end Monodromy.Tangent
