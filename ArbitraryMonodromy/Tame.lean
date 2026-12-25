module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The tame branch calculation from §3, formulated for the two coordinate
derivations in the differential basis dπ, dtₗ. We write e = n + 1 and
compute the unit part of the dπ component explicitly.
-/

namespace Monodromy.Tame
variable {k V K : Type*} [Field k] [CommRing V] [Algebra k V] [IsLocalRing V] [Field K]
    {π v b t : V} {n : ℕ}

lemma unit_part (hπ : ¬IsUnit π) (hv : IsUnit v) (he : IsUnit ((n+1 : ℕ) : V)) (z : V) :
    IsUnit (((n+1 : ℕ) : V) * v + π * z) := by
  have H : IsUnit (((n+1 : ℕ) : V) * v + π * z + -(π*z)) := by
    rw [add_neg_cancel_right]
    exact he.mul hv
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add H with h | h
  · exact h
  · exact False.elim (hπ (isUnit_of_mul_isUnit_left (by simpa using h.neg : IsUnit (π * z))))

lemma normal (D : Derivation k V V) (hπ : ¬IsUnit π) (hv : IsUnit v)
    (he : IsUnit ((n+1 : ℕ) : V)) (ht : t = π ^ (n + 1) * v) (hd : D π = 1) :
    ∃ u : V, IsUnit u ∧ D t = π ^ n * u := by
  refine ⟨_, unit_part hπ hv he (D v), ?_⟩
  rw [ht, D.leibniz, D.leibniz_pow, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
  ring

omit [IsLocalRing V] in
lemma tangent (D : Derivation k V V) (ht : t = π ^ (n + 1) * v) (hd : D π = 0) :
    D t = π ^ (n + 1) * D v := by
  rw [ht, D.leibniz, D.leibniz_pow, hd]
  simp

/-- If db = α dt + ∑ cₗ dtₗ, apply the normal coordinate D and one tangential
coordinate E. Then cₗ ∈ πV. No bound on α itself is assumed. -/
theorem coefficient (ι : V →+* K) (D E : Derivation k V V)
    (hπ : ¬IsUnit π) (hv : IsUnit v) (he : IsUnit ((n+1 : ℕ) : V))
    (ht : t = π ^ (n + 1) * v) (hb : π ∣ b)
    (hD : D π = 1) (hE : E π = 0) (α c : K)
    (db : ι (D b) = α * ι (D t)) (eb : ι (E b) = α * ι (E t) + c) :
    ∃ z : V, c = ι (π * z) := by
  obtain ⟨u, hu, du⟩ := normal D hπ hv he ht hD
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨b', rfl⟩ := hb
  have hu' : ι (D (π * b') * w) = α * ι (π ^ n) := by
    rw [map_mul, db, du, map_mul, mul_assoc, mul_assoc, ← map_mul, hw, map_one, mul_one]
  rw [E.leibniz, hE, smul_zero, add_zero, smul_eq_mul, tangent E ht hE] at eb
  refine ⟨E b' - D (π * b') * w * E v, ?_⟩
  rw [mul_sub, map_sub, map_mul ι π (_ * E v), map_mul ι _ (E v), hu', eb, pow_succ]
  simp only [map_mul, map_pow]
  ring

omit [IsLocalRing V] in
/-- Positive valuation of c implies the integral power estimate on this branch. -/
lemma power (ι : V →+* K) (hv : IsUnit v) (ht : t = π ^ (n+1) * v)
    {c : K} (hc : ∃ z : V, c = ι (π * z)) {m : ℕ} (hm : n+1 ≤ m) :
    ∃ z : V, c ^ m = ι t * ι z := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨w, hw⟩ := hv.exists_right_inv
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨w * (a ^ (n+1) * (π*a) ^ l), ?_⟩
  rw [← map_pow, ← map_mul, ht, pow_add, mul_pow, mul_assoc (π ^ (n+1)),
    mul_assoc (π ^ (n+1)), ← mul_assoc v, hw, one_mul]

end Monodromy.Tame
