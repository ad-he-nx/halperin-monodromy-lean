module

public import ArbitraryMonodromy.Etale

@[expose] public section

/-!
A short proof that a tangent derivation of the normalization preserves every
prime over the parameter. For x in such a prime, a monic equation reduces to
x^n times an element outside the prime, with n below the characteristic.
Differentiating repeatedly forces the derivative of x into the prime.
-/

namespace Monodromy.Tangent
open Polynomial
variable {O N : Type*} [CommRing O] [CommRing N] [Algebra O N]
    {p : ℕ} {m : Ideal N} {t x : N}

structure Fibre (O : Type*) [CommRing O] [Algebra O N] (t : N) (p : ℕ) : Prop where
  localize : ∀ a : O, t ∣ algebraMap O N a ∨ IsUnit (algebraMap O N a)
  small : ∀ x : N, ∃ f : O[X], f.Monic ∧ f.natDegree < p ∧ aeval x f = 0
  tame : ∀ i : ℕ, 0 < i → i < p → IsUnit (i : N)

lemma eval_split (x : N) (f : O[X]) :
    aeval x f = aeval x f.divX * x + algebraMap O N (f.coeff 0) := by
  calc
    _ = aeval x (f.divX * X + C (f.coeff 0)) := congrArg _ f.divX_mul_X_add.symm
    _ = _ := by rw [map_add, map_mul, aeval_X, aeval_C]

lemma factor_residue (H : Fibre O t p) (hm : m.IsPrime) (ht : t ∈ m)
    (hx : x ∈ m) (i : ℕ) (f : O[X]) (hi : algebraMap O N (f.coeff i) ∉ m) :
    ∃ (n : ℕ) (y : N), n ≤ i ∧ y ∉ m ∧ t ∣ aeval x f - y*x^n := by
  have aux (g : O[X]) (h : ¬t ∣ algebraMap O N (g.coeff 0)) : aeval x g ∉ m := by
    intro he
    rw [eval_split] at he
    have hu := (H.localize _).resolve_left h
    exact m.notMem_of_isUnit hu ((m.add_mem_iff_right (m.mul_mem_left _ hx)).mp he)
  induction i generalizing f with
  | zero =>
    exact ⟨0, aeval x f, le_rfl, aux f (fun he => hi (m.mem_of_dvd he ht)), by simp⟩
  | succ i ih =>
    by_cases h : t ∣ algebraMap O N (f.coeff 0)
    · obtain ⟨n,y,hn,hy,hd⟩ := ih f.divX (by rwa [coeff_divX])
      refine ⟨n+1,y,Nat.succ_le_succ hn,hy,?_⟩
      rw [eval_split]
      convert dvd_add (dvd_mul_of_dvd_left hd x) h using 1
      ring
    · exact ⟨0, aeval x f, Nat.zero_le _, aux f h, by simp⟩

lemma lower_power (H : Fibre O t p) (E : Derivation ℤ N N) (dt : E t = 0)
    (hm : m.IsPrime) (ht : t ∈ m) (hx : x ∈ m)
    (n : ℕ) (hn : n < p) (y : N) (hy : y ∉ m) (hd : t ∣ y*x^n) : E x ∈ m := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero, mul_one] at hd
    exact (hy (m.mem_of_dvd hd ht)).elim
  | succ n ih =>
    by_contra he
    let z := E y * x + (↑(n+1 : ℕ) : N) * y * E x
    have hz : z ∉ m := by
      intro h
      have h' := (m.add_mem_iff_right (m.mul_mem_left _ hx)).mp h
      have h'' := (hm.mem_or_mem h').resolve_right he
      exact m.notMem_of_isUnit (H.tame _ (Nat.succ_pos n) hn)
        ((hm.mem_or_mem h'').resolve_right hy)
    apply he
    apply ih (by omega) z hz
    obtain ⟨a, ha⟩ := hd
    refine ⟨E a, ?_⟩
    have e := congrArg E ha
    rw [E.leibniz, E.leibniz, dt, E.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul] at e
    simp only [smul_eq_mul, mul_zero, add_zero] at e
    rw [← e]
    unfold z
    ring

theorem stable (H : Fibre O t p) (E : Derivation ℤ N N) (dt : E t = 0)
    (hm : m.IsPrime) (ht : t ∈ m) (hx : x ∈ m) : E x ∈ m := by
  obtain ⟨f, hf, small, eq⟩ := H.small x
  have h : algebraMap O N (f.coeff f.natDegree) ∉ m := by
    rw [← leadingCoeff, hf.leadingCoeff, map_one]
    exact hm.ne_top ∘ (Ideal.eq_top_iff_one m).mpr
  obtain ⟨n, y, hn, hy, hd⟩ := factor_residue H hm ht hx _ f h
  rw [eq, zero_sub, dvd_neg] at hd
  exact lower_power H E dt hm ht hx n (hn.trans_lt small) y hy hd

end Monodromy.Tangent
