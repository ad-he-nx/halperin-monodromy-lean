module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-!
Large residue characteristics (§2). A point is indexed by a finite set of
coefficients. The filter atTop on these sets lets us enlarge the coefficient
ring for finitely many identities without enumerating their witnesses.
-/

noncomputable section
namespace Monodromy.Spread
open Filter Algebra
universe u

theorem integers_jacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  by_cases h : P = ⊥
  · subst P
    apply bot_unique
    intro x hx
    rw [Ideal.jacobson_bot] at hx
    have H := Int.isUnit_iff.mp (Ring.mem_jacobson_iff.mp hx 3)
    rw [Ideal.mem_bot]
    omega
  · let := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma finite_field (L : Type*) [Field L] [FiniteType ℤ L] :
    ∃ p : ℕ, Nat.Prime p ∧ CharP L p ∧ Finite L := by
  let := integers_jacobson
  let := finite_of_finite_type_of_isJacobsonRing ℤ L
  obtain ⟨p,hp⟩ := CharP.exists L
  rcases CharP.char_is_prime_or_zero L p with h | rfl
  · let : NeZero p := ⟨h.ne_zero⟩
    let := (ZMod.castHom (dvd_refl p) L).toAlgebra
    let := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) L
    exact ⟨p, h, hp, Module.finite_of_finite (ZMod p)⟩
  · let := CharP.charP_to_charZero L
    exact False.elim <| Int.not_isField (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ L) (Field.toIsField L))

variable {k : Type u} [Field k]
abbrev R (t : Finset k) := Algebra.adjoin ℤ (t : Set k)
def maxIdeal (t : Finset k) : Ideal (R t) := (Ideal.exists_maximal (R t)).choose
instance maximal (t : Finset k) : (maxIdeal t).IsMaximal :=
  (Ideal.exists_maximal (R t)).choose_spec

def K (t : Finset k) := R t ⧸ maxIdeal t
instance field (t : Finset k) : Field (K t) := Ideal.Quotient.field (maxIdeal t)
def reduce (t : Finset k) : R t →+* K t := Ideal.Quotient.mk (maxIdeal t)
def incl (t : Finset k) : R t →+* k := (R t).val.toRingHom

lemma point (t : Finset k) : ∃ p : ℕ, Nat.Prime p ∧ CharP (K t) p ∧ Finite (K t) := by
  let : FiniteType ℤ (R t) := FiniteType.adjoin_of_finite t.finite_toSet
  let : FiniteType ℤ (K t) := FiniteType.of_surjective
    (Ideal.Quotient.mkₐ ℤ (maxIdeal t)) Ideal.Quotient.mk_surjective
  exact finite_field (K t)

def prime (t : Finset k) := (point t).choose

instance isPrime (t : Finset k) : Fact (prime t).Prime := ⟨(point t).choose_spec.1⟩
instance char (t : Finset k) : CharP (K t) (prime t) := (point t).choose_spec.2.1
instance finite (t : Finset k) : Finite (K t) := (point t).choose_spec.2.2

lemma eventually_contains (x : k) : ∀ᶠ t : Finset k in atTop, x ∈ R t := by
  classical
  filter_upwards [eventually_ge_atTop ({x} : Finset k)] with t ht
  exact Algebra.subset_adjoin (ht (Finset.mem_singleton_self x))

lemma large [CharZero k] (n : ℕ) :
    ∀ᶠ t : Finset k in atTop, n < prime t := by
  filter_upwards [eventually_contains (n.factorial : k)⁻¹] with t ht
  let u : R t := ⟨_, ht⟩
  have H : (n.factorial : R t) * u = 1 := by
    apply Subtype.ext
    change incl t (n.factorial : R t) * (n.factorial : k)⁻¹ = 1
    rw [map_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')
  by_contra! h
  have e := congrArg (reduce t) H
  rw [map_mul, map_natCast, map_one, (CharP.cast_eq_zero_iff (K t) (prime t) _).mpr
    (Nat.dvd_factorial (isPrime t).out.pos h), zero_mul] at e
  exact zero_ne_one e

end Monodromy.Spread
