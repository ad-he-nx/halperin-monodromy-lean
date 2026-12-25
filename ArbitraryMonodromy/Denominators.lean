module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Tactic.Ring

@[expose] public section

/-! §3, the passage from a reduced row identity to divisibility in a possibly
nonreduced ring. T is the generic algebra and R is the subring before inverting t. -/

namespace Monodromy
open Filter

variable {T U : Type*} [CommRing T] [CommRing U] {R : Subring T} {t c : T}

/-- The denominator property of the localization at the powers of t. -/
def Clears (R : Subring T) (t : T) : Prop := ∀ a : T, ∃ n : ℕ, t ^ n * a ∈ R

/-- A common denominator for all the elements of a finite submodule. -/
lemma Clears.common (H : Clears R t) (ht : t ∈ R)
    (N : Submodule R T) (fg : N.FG) :
    ∃ n : ℕ, ∀ a ∈ N, t ^ n * a ∈ R := by
  induction N, fg using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨n, hn⟩ := H x
    refine ⟨n, ?_⟩
    intro a ha
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [Algebra.smul_def, mul_left_comm]
    exact R.mul_mem r.property hn
  | sup N M _ _ ih ih' =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := ih'
    refine ⟨n + m, ?_⟩
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [pow_add, mul_add, mul_assoc, mul_assoc, mul_left_comm (t ^ n) (t ^ m) x]
    exact R.add_mem (R.mul_mem (R.pow_mem ht m) (hn x hx))
      (R.mul_mem (R.pow_mem ht n) (hm y hy))

/-- Integrality can be checked after quotienting by nilpotents. -/
lemma lift_integral (φ : T →+* U) (hnil : ∀ a, φ a = 0 → IsNilpotent a)
    (hc : (φ.comp (algebraMap R T)).IsIntegralElem (φ c)) :
    IsIntegral R c := by
  obtain ⟨P, hp, he⟩ := hc
  rw [← Polynomial.hom_eval₂] at he
  obtain ⟨n, hn⟩ := hnil _ he
  exact ⟨P ^ n, hp.pow n, by rwa [Polynomial.eval₂_pow]⟩

/-- A coefficient lying in the radical of t in the integral closure of the
reduction. This formulation avoids any choice of lift for the quotient c^m/t. -/
def Small (R : Subring T) (t : T) (φ : T →+* U) (c : T) : Prop :=
  ∃ (m : ℕ) (z : U), 0 < m ∧ φ c ^ m = φ t * z ∧
    (φ.comp (algebraMap R T)).IsIntegralElem z

lemma Small.lift {φ : T →+* U} (hc : Small R t φ c)
    (ht : IsUnit t) (hnil : ∀ a, φ a = 0 → IsNilpotent a) :
    ∃ (m : ℕ) (z : T), 0 < m ∧ c ^ m = t * z ∧ IsIntegral R z := by
  obtain ⟨m, z, hm, he, hi⟩ := hc
  obtain ⟨a, ha⟩ := ht.exists_left_inv
  refine ⟨m, a * c ^ m, hm, ?_, lift_integral φ hnil ?_⟩
  · rw [← mul_assoc, mul_comm t, ha, one_mul]
  · rwa [map_mul, map_pow, he, ← mul_assoc, ← map_mul, ha, map_one, one_mul]

/-- Every sufficiently large ordinary power of the lifted coefficient
belongs to tR. No uniform bound on the nilradical of T is needed. -/
theorem Small.eventually {φ : T →+* U} (hc : Small R t φ c)
    (ht : t ∈ R) (unit : IsUnit t) (clear : Clears R t)
    (hnil : ∀ a, φ a = 0 → IsNilpotent a) :
    ∀ᶠ q : ℕ in atTop, ∃ r ∈ R, c ^ q = t * r := by
  obtain ⟨m, z, hm, he, hz⟩ := hc.lift unit hnil
  have hc' : IsIntegral R c := by
    refine IsIntegral.of_pow hm ?_
    rw [he]
    exact (show IsIntegral R t from isIntegral_algebraMap (x := (⟨t, ht⟩ : R))).mul hz
  let A := Algebra.adjoin R ({c, z} : Set T)
  have fg : A.toSubmodule.FG := by
    apply fg_adjoin_of_finite (Set.finite_singleton z |>.insert c)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a (rfl | rfl) <;> assumption
  obtain ⟨u, hu⟩ := clear.common ht _ fg
  have hcA : c ∈ A := Algebra.subset_adjoin (by simp)
  have hzA : z ∈ A := Algebra.subset_adjoin (by simp)
  filter_upwards [eventually_ge_atTop (m * (u + 1))] with q hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  refine ⟨_, hu _ (A.mul_mem (A.pow_mem hzA (u + 1)) (A.pow_mem hcA d)), ?_⟩
  rw [pow_add, pow_mul, he, mul_pow, pow_succ t]
  ring

end Monodromy
