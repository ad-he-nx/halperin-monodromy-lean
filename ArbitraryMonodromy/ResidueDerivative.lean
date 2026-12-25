module

public import ArbitraryMonodromy.Ramification

@[expose] public section

/-! A bounded multiple of the derivation which kills the base modulo a
prime kills the whole normalization modulo that prime. This is the residue
separability argument in the form needed to remove a putative pole. -/

namespace Monodromy.Tangent
open Polynomial
variable {O N : Type*} [CommRing O] [CommRing N] [Algebra O N]
    {p : ℕ} {m : Ideal N} {t x : N}

lemma derivative_mod (E : Derivation ℤ N N) (base : ∀ a : O, E (algebraMap O N a) ∈ m)
    (x : N) (f : O[X]) :
    E (aeval x f) - aeval x (derivative f) * E x ∈ m := by
  induction f using Polynomial.induction_on with
  | C a => simpa using base a
  | add f g hf hg =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact m.add_mem hf hg
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_mul, aeval_X,
      map_add, map_mul _ _ X, aeval_X, E.leibniz, smul_eq_mul, smul_eq_mul]
    convert m.mul_mem_left x ih using 1
    ring

lemma separable_residue (H : Fibre O t p) (E : Derivation ℤ N N) (dt : E t = 0)
    (hm : m.IsPrime) (ht : t ∈ m) (base : ∀ a : O, E (algebraMap O N a) ∈ m)
    (n : ℕ) (hn : n < p) (f : O[X]) (hf : f.natDegree ≤ n)
    (coeff : algebraMap O N (f.coeff n) ∉ m) (hx : aeval x f ∈ m) : E x ∈ m := by
  induction n generalizing f with
  | zero =>
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hf)
    exact (coeff (by rw [← aeval_C x, ← e]; exact hx)).elim
  | succ n ih =>
    have pos : f.natDegree ≠ 0 := by
      intro h
      rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero] at coeff
      exact coeff (m.zero_mem)
    have h := stable H E dt hm ht hx
    have d := derivative_mod E base x f
    have he := (m.sub_mem_iff_right h).mp d
    rcases hm.mem_or_mem he with h' | h'
    · apply ih (by omega) (derivative f) (by have := natDegree_derivative_lt pos; omega) _ h'
      rw [coeff_derivative, ← Nat.cast_succ, map_mul, map_natCast]
      intro mem
      exact m.notMem_of_isUnit (H.tame _ (Nat.succ_pos n) hn) ((hm.mem_or_mem mem).resolve_left coeff)
    · exact h'

theorem kills_residue (H : Fibre O t p) (E : Derivation ℤ N N) (dt : E t = 0)
    (hm : m.IsPrime) (ht : t ∈ m) (base : ∀ a : O, E (algebraMap O N a) ∈ m) (x : N) :
    E x ∈ m := by
  obtain ⟨f, hf, small, eq⟩ := H.small x
  apply separable_residue H E dt hm ht base _ small f le_rfl _ (eq ▸ m.zero_mem)
  rw [← leadingCoeff, hf.leadingCoeff, map_one]
  exact m.notMem_of_isUnit isUnit_one

end Monodromy.Tangent
