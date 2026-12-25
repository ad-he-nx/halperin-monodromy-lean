module

public import ArbitraryMonodromy.Weights
public import Mathlib.RingTheory.MvPolynomial.Expand
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-! Reflection of ideal membership by Frobenius on the ambient polynomial ring.
The proof projects a sum of arbitrary multiples of expanded equations onto the
exponents divisible by q, then untwists the field coefficients. -/

namespace Monodromy
open MvPolynomial

variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {q : ℕ}

private lemma project_multiple (hq : q ≠ 0) (f a : S) :
    ∃ b : S, ∀ m : ι →₀ ℕ, (a * expand q f).coeff (q • m) = (b * f).coeff m := by
  classical
  induction a using MvPolynomial.induction_on' with
  | add a c ha hc =>
    obtain ⟨b, hb⟩ := ha
    obtain ⟨d, hd⟩ := hc
    exact ⟨b + d, fun m => by simp only [add_mul, AddMonoidAlgebra.coeff_add, add_apply, hb, hd]⟩
  | monomial u r =>
    by_cases h : ∃ v, u = q • v
    · obtain ⟨v, rfl⟩ := h
      exact ⟨monomial v r, fun m => by rw [← expand_monomial, ← map_mul, coeff_expand_smul _ hq]⟩
    refine ⟨0, fun m => ?_⟩
    rw [zero_mul, AddMonoidAlgebra.coeff_zero, zero_apply, coeff_monomial_mul']
    split
    · rename_i hu
      apply mul_eq_zero_of_right
      by_contra hn
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (support_expand_subset f (mem_support_iff.mpr hn))
      apply h
      refine ⟨m - v, ?_⟩
      have hh := tsub_add_cancel_of_le hu
      rw [← hv] at hh
      ext i
      have hi := DFunLike.congr_fun hh i
      simp only [add_apply, smul_apply, smul_eq_mul] at hi
      simp only [smul_apply, Finsupp.tsub_apply, smul_eq_mul, Nat.mul_sub]
      omega
    · rfl

lemma expand_reflect (hq : q ≠ 0) (fs : List S) (y : S)
    (hy : expand q y ∈ Ideal.ofList (fs.map (expand q))) : y ∈ Ideal.ofList fs := by
  suffices ∀ z ∈ Ideal.ofList (fs.map (expand q)), ∃ t ∈ Ideal.ofList fs,
      ∀ m : ι →₀ ℕ, z.coeff (q • m) = t.coeff m by
    obtain ⟨t, ht, he⟩ := this _ hy
    rwa [show y = t from MvPolynomial.ext _ _ fun m => (coeff_expand_smul q hq y m).symm.trans (he m)]
  clear hy
  induction fs with
  | nil =>
    intro z hz
    simp only [List.map_nil, Ideal.ofList_nil, Ideal.mem_bot] at hz
    subst z
    exact ⟨0, Ideal.zero_mem _, by simp⟩
  | cons f fs ih =>
    intro z hz
    rw [List.map_cons, Ideal.ofList_cons, Ideal.mem_span_singleton_sup] at hz
    obtain ⟨a, c, hc, rfl⟩ := hz
    obtain ⟨b, hb⟩ := project_multiple hq f a
    obtain ⟨t, ht, he⟩ := ih _ hc
    refine ⟨b * f + t, ?_, by simp only [AddMonoidAlgebra.coeff_add, add_apply, hb, he, implies_true]⟩
    rw [Ideal.ofList_cons, Ideal.mem_span_singleton_sup]
    exact ⟨b, t, ht, rfl⟩

variable (p : ℕ) [ExpChar k p]

lemma row_frobenius (n : ℕ) [Fintype ι] (f : S) (Y : ι → S) :
    row (p ^ n) f (fun i => Y i ^ p ^ n) = row 1 f Y ^ p ^ n := by
  rw [← iterateFrobenius_def p n (row 1 f Y), row, row, map_sum]
  simp only [pow_one, map_mul, iterateFrobenius_def]

lemma power_mem (n : ℕ) {fs : List (MvPolynomial ι k)} {z : MvPolynomial ι k}
    (hz : z ∈ Ideal.ofList fs) : z ^ p ^ n ∈ thick ⊥ fs (p ^ n) := by
  have h := Ideal.mem_map_of_mem (iterateFrobenius (MvPolynomial ι k) p n) hz
  rw [Ideal.map_ofList] at h
  rw [thick, sup_bot_eq]
  exact h

/-- §4, initial nonvanishing. The field only needs to be perfect. -/
theorem power_reflect [PerfectRing k p] (n : ℕ) (fs : List S) (y : S)
    (hy : y ^ p ^ n ∈ thick ⊥ fs (p ^ n)) : y ∈ Ideal.ofList fs := by
  let e := (iterateFrobeniusEquiv k p n).symm.toRingHom
  have un (z : S) : MvPolynomial.map e (z ^ p ^ n) = expand (p ^ n) z := by
    rw [← map_iterateFrobenius_expand p, map_map]
    have h : e.comp (iterateFrobenius k p n) = RingHom.id k :=
      RingHom.ext fun x => (iterateFrobeniusEquiv k p n).symm_apply_apply x
    rw [h, map_id]
  rw [thick, sup_bot_eq] at hy
  have h := Ideal.mem_map_of_mem (MvPolynomial.map e) hy
  rw [un, Ideal.map_ofList, List.map_map] at h
  simp only [Function.comp_def, un] at h
  exact expand_reflect (pow_ne_zero n (expChar_ne_zero k p)) fs y h

end Monodromy
