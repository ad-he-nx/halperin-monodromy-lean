module

public import ArbitraryMonodromy.AtX
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

@[expose] public section

/-!
Generic separability for an entire reduced algebra of dimension below
the characteristic. We do not have to choose its field factors or
enumerate their minimal primes. A squarefree annihilator suffices.
-/

namespace Monodromy.Parameters
open Polynomial Module
open scoped nonZeroDivisors
variable {F U : Type*} [Field F] [CommRing U] [IsReduced U] [Algebra F U]
    [FiniteDimensional F U]

lemma squarefree_minpoly (F : Type*) [Field F] [Algebra F U] [FiniteDimensional F U] (x : U) :
    Squarefree (minpoly F x) := by
  apply (isRadical_iff_squarefree_of_ne_zero
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) x))).mp
  intro n g hg
  apply minpoly.dvd F x
  apply eq_zero_of_pow_eq_zero (n := n)
  rw [← map_pow]
  obtain ⟨q, hq⟩ := hg
  rw [hq, map_mul, minpoly.aeval, zero_mul]

lemma separable_small {f : F[X]} (sq : Squarefree f) (small : f.natDegree < ringChar F) :
    f.Separable := by
  refine isCoprime_of_irreducible_dvd (fun h => sq.ne_zero h.1) ?_
  intro g irr dvd he
  have sep := irr.separable_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt irr.natDegree_pos ((natDegree_le_of_dvd dvd sq.ne_zero).trans_lt small))
  obtain ⟨q, rfl⟩ := dvd
  rw [derivative_mul, dvd_add_left (dvd_mul_right g _)] at he
  exact irr.not_isUnit (sq _ (mul_dvd_mul_left _ (sep.dvd_of_dvd_mul_left he)))

theorem derivative_unit (F : Type*) [Field F] [Algebra F U] [FiniteDimensional F U]
    (small : finrank F U < ringChar F) (x : U) :
    IsUnit (aeval x (derivative (minpoly F x))) := by
  have H := separable_small (squarefree_minpoly F x) ((minpoly.natDegree_le x).trans_lt small)
  rw [separable_def] at H
  have h := H.map (aeval x).toRingHom
  change IsCoprime (aeval x (minpoly F x)) (aeval x (derivative (minpoly F x))) at h
  rwa [minpoly.aeval, isCoprime_zero_left] at h

/-- Clear all denominators simultaneously while retaining an invertible
derivative on every reduced component. -/
theorem clear_equation (P : Type*) [CommRing P] [IsDomain P]
    [Algebra P F] [IsFractionRing P F] (small : finrank F U < ringChar F) (x : U) :
    ∃ f : P[X], aeval x (f.map (algebraMap P F)) = 0 ∧
      IsUnit (aeval x ((derivative f).map (algebraMap P F))) := by
  let g := minpoly F x
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec P⁰ g
  let a := algebraMap P F d
  have ne : a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have e : d • g = a • g := (IsScalarTower.algebraMap_smul F d g).symm
  refine ⟨IsLocalization.integerNormalization P⁰ g, ?_, ?_⟩
  · rw [he, e, smul_eq_C_mul, map_mul, minpoly.aeval, mul_zero]
  · rw [← derivative_map, he, e, derivative_smul, smul_eq_C_mul, map_mul, aeval_C]
    exact ((isUnit_iff_ne_zero.mpr ne).map (algebraMap F U)).mul (derivative_unit F small x)

end Monodromy.Parameters
