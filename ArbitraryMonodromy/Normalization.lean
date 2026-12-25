module

public import ArbitraryMonodromy.Poles

@[expose] public section

/-!
Preservation of the normalization and its special fibre under an absolute
derivation fixing the local parameter. The denominator ideal contains a
nonzero element of the base since the normalization is finite.
-/

namespace Monodromy.Tangent
open Module
variable {O N K : Type*} [CommRing O] [IsDomain O] [CommRing N] [Field K]
    [Algebra O N] [Algebra N K] [Algebra O K] [IsScalarTower O N K]
    [IsIntegralClosure N O K] [IsNoetherian O N] [Algebra.IsAlgebraic O K]
    {D : Derivation ℤ K K} {d : Derivation ℤ O O} {p : ℕ} {t : O}

lemma bound (N : Type*) [CommRing N] [Algebra O N] [Algebra N K] [IsScalarTower O N K]
    [IsIntegralClosure N O K] [IsNoetherian O N]
    (hd : ∀ a, D (algebraMap O K a) = algebraMap O K (d a)) :
    ∃ c : O, c ≠ 0 ∧ algebraMap O N c ∈ denominators (algebraMap N K) D := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (⊤ : Submodule O N))
  obtain ⟨c,hc,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples O
    (s.image fun x => D (algebraMap N K x))
  refine ⟨c,hc,?_⟩
  intro x
  rw [← IsScalarTower.algebraMap_apply O N K, ← IsIntegralClosure.isIntegral_iff (A := N) (R := O)]
  have hx : x ∈ Submodule.span O (s : Set N) := hs.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rw [← Algebra.smul_def]
    exact h _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  | zero => simpa using (isIntegral_zero : IsIntegral O (0 : K))
  | add y z _ _ hy hz => rw [map_add, map_add, mul_add]; exact hy.add hz
  | smul a y _ ih =>
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply O N K, D.leibniz, hd,
      smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm]
    have hy : IsIntegral O (algebraMap N K y) :=
      (IsIntegralClosure.isIntegral_iff (A := N)).mpr ⟨_,rfl⟩
    exact ((isIntegral_algebraMap).mul ih).add
      ((isIntegral_algebraMap).mul (hy.mul isIntegral_algebraMap))

omit [Algebra.IsAlgebraic O K] [IsDomain O] in
include O in
lemma determinant (m : Ideal N) (ne : m ≠ ⊥)
    (z : K) (hz : ∀ a ∈ m, ∃ y ∈ m, algebraMap N K y = z * algebraMap N K a) :
    ∃ y, algebraMap N K y = z := by
  let L := (Algebra.linearMap N K).restrictScalars O
  let M := (m.restrictScalars O).map L
  have hn : M ≠ ⊥ := by
    intro e
    apply ne
    apply bot_unique
    intro a ha
    have H : L a ∈ M := ⟨a, ha, rfl⟩
    rw [e, Submodule.mem_bot] at H
    exact (IsIntegralClosure.algebraMap_injective N O K) (H.trans (map_zero _).symm)
  rw [← IsIntegralClosure.isIntegral_iff (A := N) (R := O)]
  apply isIntegral_of_smul_mem_submodule M hn ((IsNoetherian.noetherian _).map L)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨y, hy, he⟩ := hz a ha
  exact ⟨y, hy, he⟩

theorem normalize (H : Fibre O (algebraMap O N t) p)
    (ne : algebraMap O K t ≠ 0)
    (clears : ∀ c : O, c ≠ 0 → ∃ n : ℕ, c ∣ t^n)
    (dt : d t = 0) (hd : ∀ a, D (algebraMap O K a) = algebraMap O K (d a)) :
    ∃ E : Derivation ℤ N N, E (algebraMap O N t) = 0 ∧
      ∀ x, algebraMap N K (E x) = D (algebraMap N K x) := by
  have : IsNoetherianRing N := isNoetherianRing_iff.mpr (isNoetherian_of_tower O inferInstance)
  let φ := algebraMap N K
  let I := denominators φ D
  have inj := IsIntegralClosure.algebraMap_injective N O K
  have mem (m : Ideal N) (prime : m.IsPrime) (le : I ≤ m) : algebraMap O N t ∈ m := by
    obtain ⟨c,hc,hm⟩ := bound N hd
    obtain ⟨n,hn⟩ := clears c hc
    apply prime.mem_of_pow_mem n
    rw [← map_pow]
    exact m.mem_of_dvd (map_dvd _ hn) (le hm)
  suffices eq : ∃ E : Derivation ℤ N N, ∀ x, φ (E x) = D (φ x) by
    obtain ⟨E, hE⟩ := eq
    refine ⟨E, inj ?_, hE⟩
    rw [hE, ← IsScalarTower.algebraMap_apply O N K, hd, dt, map_zero, map_zero]
  apply remove_poles inj
  · intro m prime le a ha x
    obtain ⟨E, hE⟩ := induce inj ha
    have base (y : O) : E (algebraMap O N y) = a * algebraMap O N (d y) := by
      apply inj
      rw [hE, map_mul, ← IsScalarTower.algebraMap_apply O N K, hd,
        IsScalarTower.algebraMap_apply O N K (d y)]
    have ht : E (algebraMap O N t) = 0 := by rw [base, dt, map_zero, mul_zero]
    exact ⟨_, kills_residue H E ht prime (mem _ prime le)
      (fun y => by rw [base]; exact m.mul_mem_right _ (le ha)) x, hE x⟩
  · intro m prime le
    apply determinant (O := O) m
    intro e
    have ht := mem m prime le
    rw [e, Ideal.mem_bot] at ht
    exact ne (by rw [IsScalarTower.algebraMap_apply O N K, ht, map_zero])

end Monodromy.Tangent
