module

public import ArbitraryMonodromy.Generic

@[expose] public section

/-!
The local chart at the parameter X. The subring consists of fractions
with a denominator having nonzero constant coefficient. This constructs
contraction, the denominator condition, and the nilpotent reduction map
from the two consecutive free modules.
-/

noncomputable section
namespace Monodromy.Parameters
open Polynomial
universe u v
variable {S : Type u} [CommRing S] {R : Type v} [CommRing R] [IsDomain R]
    {J : Ideal S} {h : S} {p : R →+* S} {T : Type u} [CommRing T]

omit [IsDomain R] in
lemma factor_X {d : R[X]} (hd : d ≠ 0) :
    ∃ (n : ℕ) (u : R[X]), u.coeff 0 ≠ 0 ∧ d = X ^ n * u := by
  classical
  have H : ∃ n : ℕ, d.coeff n ≠ 0 := by
    by_contra! h
    exact hd (by ext n; rw [h, coeff_zero])
  have dvd : X ^ Nat.find H ∣ d := by
    refine X_pow_dvd_iff.mpr fun i hi => ?_
    exact not_ne_iff.mp (Nat.find_min H hi)
  obtain ⟨u, hu⟩ := dvd
  refine ⟨_, u, ?_, hu⟩
  have hn := Nat.find_spec H
  rwa [← coeff_X_pow_mul u (Nat.find H) 0, ← hu, zero_add]

lemma nonzero_mul {a b : R[X]} (ha : a.coeff 0 ≠ 0) (hb : b.coeff 0 ≠ 0) :
    (a*b).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]
  exact mul_ne_zero ha hb

namespace Generic
variable (A : Generic J (adjoin p h) T)

def localRing : Subring T where
  carrier := {z | ∃ d : R[X], d.coeff 0 ≠ 0 ∧ ∃ x : S, A.ψ (adjoin p h d) * z = A.ψ x}
  one_mem' := ⟨1, by simp, 1, by simp⟩
  zero_mem' := ⟨1, by simp, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨d,hd,x,hx⟩ ⟨e,he,y,hy⟩
    refine ⟨d*e, nonzero_mul hd he, adjoin p h e * x + adjoin p h d * y, ?_⟩
    simp only [map_add, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro a ⟨d,hd,x,hx⟩
    exact ⟨d, hd, -x, by rw [map_neg, mul_neg, hx]⟩
  mul_mem' := by
    rintro a b ⟨d,hd,x,hx⟩ ⟨e,he,y,hy⟩
    refine ⟨d*e, nonzero_mul hd he, x*y, ?_⟩
    rw [map_mul, map_mul, map_mul, ← hx, ← hy]
    ring

lemma base (a : S) : A.ψ a ∈ A.localRing :=
  ⟨1, by simp, a, by simp⟩

lemma clear : Clears A.localRing (A.ψ h) := by
  intro z
  obtain ⟨d, hd, x, e⟩ := A.fraction z
  obtain ⟨n, u, hu, rfl⟩ := factor_X hd
  refine ⟨n, u, hu, x, ?_⟩
  rw [map_mul, map_pow, adjoin_X, map_mul, map_pow] at e
  rw [← e]
  ring

lemma contract {β : Type*} [Fintype β] {b : β → S} (small : Free (cut J h) p b)
    (a : S) (H : ∃ z ∈ A.localRing, A.ψ a = A.ψ h * z) : a ∈ cut J h := by
  obtain ⟨z, ⟨d, hd, x, hx⟩, ha⟩ := H
  have e : adjoin p h d * a - h*x ∈ J := by
    rw [← A.kernel, map_sub, map_mul, map_mul, ha, mul_left_comm, hx, sub_self]
  apply small.regular hd
  refine cut_iff.mpr ⟨x - adjoin p h d.divX * a, ?_⟩
  rw [expand p h d] at e
  convert e using 1
  ring

end Generic

open MvPolynomial in
def Generic.chart {ι : Type u} {k : Type u} [Field k]
    {J : Ideal (MvPolynomial ι k)} {h : MvPolynomial ι k} {p : R →+* MvPolynomial ι k}
    {β : Type*} [Fintype β] {b : β → MvPolynomial ι k}
    (A : Generic J (adjoin p h) T) (small : Free (cut J h) p b) :
    Chart J h T (T ⧸ nilradical T) where
  ψ := A.ψ
  R := A.localRing
  φ := Ideal.Quotient.mk (nilradical T)
  base := A.base
  kills a ha := (A.kernel a).mpr ha
  contract := A.contract small
  unit := by simpa using A.unit X X_ne_zero
  clear := A.clear
  nil a ha := mem_nilradical.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)

end Monodromy.Parameters
