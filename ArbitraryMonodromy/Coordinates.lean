module

public import ArbitraryMonodromy.Tame
public import ArbitraryMonodromy.Branch

@[expose] public section

/-!
Coordinate calculation on a branch of the normalization. The input is a pair
of coordinate systems with the dual derivations for dπ and the remaining dtᵢ.
We derive both differential equations from the same reduced gradient identity.
-/

namespace Monodromy.Chart
open MvPolynomial
universe u
variable {ι k : Type*} [Field k] {T U : Type u} [CommRing T] [CommRing U]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {h b : MvPolynomial ι k} {C : Chart J h T U}
    {m r p : ℕ} {a : Fin m → MvPolynomial ι k} {f : Fin r → MvPolynomial ι k}
    {V K : Type u} [CommRing V] [Algebra k V] [IsLocalRing V] [Field K]

/-- Variables and parameters evaluated on a single branch. -/
structure Coordinates (C : Chart J h T U) (f : Fin r → S) (p : ℕ)
    (V K : Type u) [CommRing V] [Algebra k V] [IsLocalRing V] [Field K] where
  ev : S →ₐ[k] V
  incl : V →+* K
  inj : Function.Injective incl
  res : U →+* K
  compat : ∀ z, incl (ev z) = res (C.φ (C.ψ z))
  π : V
  prime : Prime π
  v : V
  unit : IsUnit v
  n : ℕ
  tame : n + 1 < p
  parameter : ev h = π ^ (n + 1) * v
  D : Derivation k V V
  E : Fin r → Derivation k V V
  normal : D π = 1
  tangent : ∀ j, E j π = 0
  rest : ∀ j, D (ev (f j)) = 0
  dual : ∀ j l, E j (ev (f l)) = if l = j then 1 else 0

/-- The order on terms is h, the radical generators, then the remaining parameters. -/
abbrev Terms (m r : ℕ) := Option (Fin m ⊕ Fin r)

def rows (h : S) (a : Fin m → S) (f : Fin r → S) : Terms m r → S
  | none => h
  | some (.inl j) => a j
  | some (.inr l) => f l

noncomputable def gradient (C : Chart J h T U) (b : S) : ι → U :=
  fun i => C.φ (C.ψ (pderiv i b))

namespace Coordinates
variable (B : Coordinates C f p V K)

lemma kills {z : S} (hz : z ∈ J) : B.ev z = 0 := by
  apply B.inj
  rw [B.compat, C.kills _ hz, map_zero, map_zero, map_zero]

lemma kills_radical {z : S} (hz : z ∈ J.radical) : B.ev z = 0 := by
  obtain ⟨l, hl⟩ := hz
  have H := B.kills hl
  apply B.inj
  rw [map_zero]
  apply eq_zero_of_pow_eq_zero (n := l)
  rw [← map_pow, ← map_pow, H, map_zero]

lemma divides (hb : b ∈ (cut J h).radical) : B.π ∣ B.ev b := by
  obtain ⟨l, hl⟩ := hb
  obtain ⟨z, hz, y, hy, e⟩ := Submodule.mem_sup.mp hl
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
  apply B.prime.dvd_of_dvd_pow (n := l)
  rw [← map_pow, ← e, map_add, B.kills hy, add_zero, map_mul, B.parameter, pow_succ']
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

variable [Fintype ι]

lemma chain (L : Derivation k V V) (z : S) :
    B.incl (L (B.ev z)) =
      ∑ i, B.res (gradient C z i) * B.incl (L (B.ev (X i))) := by
  classical
  simp only [gradient, ← B.compat]
  induction z using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, L.map_algebraMap, map_zero]
    simp [MvPolynomial.algebraMap_eq]
  | add z y hz hy =>
    simp only [map_add, hz, hy, add_mul, Finset.sum_add_distrib]
  | mul_X z i hz =>
    rw [map_mul, L.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hz]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
      apply_ite B.ev, map_zero, apply_ite B.incl, ite_mul, zero_mul,
      mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    ring_nf

lemma evaluate (L : Derivation k V V) (g : Terms m r → S) (c : Terms m r → U)
    (eq : ∑ i, c i • gradient C (g i) = gradient C b) :
    B.incl (L (B.ev b)) = ∑ j, B.res (c j) * B.incl (L (B.ev (g j))) := by
  rw [B.chain, ← eq]
  simp only [fun j => B.chain L (g j), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma valuation [CharP k p] (ha : ∀ j, a j ∈ J.radical) (hb : b ∈ (cut J h).radical)
    (c : Terms m r → U) (eq : ∑ i, c i • gradient C (rows h a f i) = gradient C b)
    (j : Fin r) :
    ∃ z, B.res (c (some (.inr j))) = B.incl (B.π * z) := by
  have he : IsUnit ((B.n + 1 : ℕ) : V) := by
    have H : ((B.n + 1 : ℕ) : k) ≠ 0 := fun h0 =>
      Nat.not_dvd_of_pos_of_lt (Nat.succ_pos B.n) B.tame ((CharP.cast_eq_zero_iff k p _).mp h0)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr H).map (algebraMap k V)
  apply Tame.coefficient B.incl B.D (B.E j) B.prime.not_isUnit B.unit he
    B.parameter (B.divides hb) B.normal (B.tangent j) (B.res (c none))
  · simpa [Fintype.sum_option, Fintype.sum_sum_type, rows,
      fun i => B.kills_radical (ha i), B.rest] using B.evaluate B.D _ c eq
  · simpa [Fintype.sum_option, Fintype.sum_sum_type, rows,
      fun i => B.kills_radical (ha i), B.dual, apply_ite B.incl, mul_ite] using
      B.evaluate (B.E j) _ c eq

end Coordinates
end Monodromy.Chart
