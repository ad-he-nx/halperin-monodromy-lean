module

public import ArbitraryMonodromy.Reduction
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization

@[expose] public section

/-! The local base for one step. The proof that it is a DVR works for
any domain of coefficients. Its only nonunit parameter is X, up to powers
and multiplication by units. -/

noncomputable section
namespace Monodromy.Parameters
open Polynomial
variable (R : Type*) [CommRing R] [IsDomain R]

def line : Ideal R[X] := Ideal.span {X}

instance line_prime : (line R).IsPrime := (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

lemma line_mem (x : R[X]) : x ∈ (line R).primeCompl ↔ x.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, line, Ideal.mem_span_singleton, X_dvd_iff]

variable (O : Type*) [CommRing O] [Algebra R[X] O] [IsLocalization.AtPrime O (line R)]

def axis : O := algebraMap R[X] O X

lemma axis_prime : Prime (axis R O) := by
  have hn : axis R O ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective O (line R).primeCompl_le_nonZeroDivisors)).mpr X_ne_zero
  have H := Ideal.isPrime_map_of_isLocalizationAtPrime (S := O) (line R) le_rfl
  change (Ideal.map _ (Ideal.span {X})).IsPrime at H
  rw [Ideal.map_span, Set.image_singleton] at H
  exact (Ideal.span_singleton_prime hn).mp H

variable {O}

lemma axis_factor {a : O} (ha : a ≠ 0) : ∃ n : ℕ, Associated (axis R O ^ n) a := by
  obtain ⟨⟨x, d⟩, e⟩ := IsLocalization.surj (line R).primeCompl a
  change a * algebraMap R[X] O d = algebraMap R[X] O x at e
  have hu := IsLocalization.map_units O d
  have hx : x ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact ha (hu.mul_left_inj.mp (e.trans (zero_mul _).symm))
  obtain ⟨n,u,hu',rfl⟩ := factor_X hx
  rw [map_mul, map_pow] at e
  have unit := (IsLocalization.AtPrime.isUnit_to_map_iff O (line R) _).mpr ((line_mem R u).mpr hu')
  refine ⟨n, ?_⟩
  apply Associated.trans _ (associated_mul_unit_left a _ hu)
  rw [e]
  exact associated_mul_unit_right _ _ unit

lemma axis_dvr (O : Type*) [CommRing O] [IsDomain O] [Algebra R[X] O]
    [IsLocalization.AtPrime O (line R)] : IsDiscreteValuationRing O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨axis R O, (axis_prime R O).irreducible, fun hx => axis_factor R hx⟩

lemma axis_local (a : O) : axis R O ∣ a ∨ IsUnit a := by
  by_cases ha : a = 0
  · exact Or.inl (ha.symm ▸ dvd_zero _)
  obtain ⟨n, h⟩ := axis_factor R ha
  cases n with
  | zero => rw [pow_zero] at h; exact Or.inr (h.isUnit_iff.mp isUnit_one)
  | succ n => exact Or.inl (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h.dvd)

lemma axis_clears (a : O) (ha : a ≠ 0) : ∃ n : ℕ, a ∣ axis R O ^ n := by
  obtain ⟨n,h⟩ := axis_factor R ha
  exact ⟨n,h.dvd'⟩

end Monodromy.Parameters
