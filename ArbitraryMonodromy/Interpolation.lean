module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Scalar interpolation for the logarithm argument in §§1 and 5. We never use
a root bound for polynomials over the possibly nonreduced fibre algebra.
The coefficients of the derivative at zero are obtained over the ground field.
-/

noncomputable section
namespace Monodromy.Interpolation
open Polynomial Finset
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] {m : ℕ}

/-- The interpolation nodes 0,…,m−1 are distinct. -/
def Nodes (k : Type*) [Field k] (m : ℕ) : Prop :=
  Set.InjOn (Nat.cast : ℕ → k) (range m : Set ℕ)

lemma nodes_zero [CharZero k] (m : ℕ) : Nodes k m := Nat.cast_injective.injOn

lemma nodes_prime (p : ℕ) [CharP k p] : Nodes k p := by
  intro i hi j hj hij
  simp only [mem_coe, mem_range] at hi hj
  have aux (a b : ℕ) (ha : a < p) (e : (a : k) = b) (le : b ≤ a) : a = b := by
    have hz : ((a - b : ℕ) : k) = 0 := by rw [Nat.cast_sub le, e, sub_self]
    have dv : p ∣ a - b := (CharP.cast_eq_zero_iff k p _).mp hz
    by_contra hn
    have := Nat.le_of_dvd (show 0 < a - b by omega) dv
    omega
  rcases le_total j i with h | h
  · exact aux i j hi hij h
  · exact (aux j i hj hij.symm h).symm

lemma Nodes.factorial (grid : Nodes k m) {d : ℕ} (hd : d < m) :
    (d.factorial : k) ≠ 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_ne_zero (fun he => ?_) (ih (by omega))
    have := grid (show d + 1 ∈ (range m : Set ℕ) from mem_range.mpr hd)
      (show 0 ∈ (range m : Set ℕ) from mem_range.mpr (by omega)) (he.trans (Nat.cast_zero.symm))
    omega

/-- Scalar weight of the value at node i when differentiating at 0. -/
def weight (k : Type*) [Field k] (m i : ℕ) : k :=
  (derivative (Lagrange.basis (range m) (Nat.cast : ℕ → k) i)).eval 0

lemma moment (grid : Nodes k m) (P : k[X]) (h : P.natDegree < m) :
    ∑ i ∈ range m, weight k m i * P.eval (i : k) = (derivative P).eval 0 := by
  have hd : P.degree < ((range m).card : WithBot ℕ) := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)
  have he := Lagrange.eq_interpolate grid hd
  calc
    _ = (derivative (Lagrange.interpolate (range m) (Nat.cast : ℕ → k)
        (fun i : ℕ => P.eval (i : k)))).eval 0 := by
      simp only [Lagrange.interpolate_apply, map_sum, eval_finsetSum, derivative_mul,
        derivative_C, zero_mul, zero_add, eval_mul, eval_C, weight]
      apply sum_congr rfl
      intro i _
      exact mul_comm _ _
    _ = _ := congrArg (fun Q => (derivative Q).eval 0) he.symm

/-- A sequence is polynomial of degree ≤d if it is in the span of scalar polynomial
sequences times constant vectors. The statement makes sense without choosing a basis. -/
def paths (k A : Type*) [Field k] [CommRing A] [Algebra k A] (d : ℕ) :
    Submodule k (ℕ → A) :=
  Submodule.span k {f | ∃ (P : k[X]) (x : A), P.natDegree ≤ d ∧ f = fun i : ℕ => P.eval (i : k) • x}

/-- Apply the differentiation weights to an arbitrary sequence. -/
def slope (k : Type*) [Field k] [Algebra k A] (m : ℕ) : (ℕ → A) →ₗ[k] A where
  toFun f := ∑ i ∈ range m, weight k m i • f i
  map_add' f g := by simp [smul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..

lemma slope_poly (grid : Nodes k m) (P : k[X]) (hp : P.natDegree < m) (x : A) :
    slope k m (fun i : ℕ => P.eval (i : k) • x) = (derivative P).eval 0 • x := by
  change ∑ i ∈ range m, weight k m i • (P.eval (i : k) • x) = _
  rw [← moment grid P hp, sum_smul]
  simp only [smul_smul]

lemma slope_const (grid : Nodes k m) (hm : 0 < m) (x : A) :
    slope k m (fun _ => x) = 0 := by
  simpa using slope_poly grid (1 : k[X]) (by simpa) x

lemma slope_linear (grid : Nodes k m) (hm : 1 < m) (x : A) :
    slope k m (fun i : ℕ => (i : k) • x) = x := by
  simpa using slope_poly grid X (by simpa) x

private lemma product_atom (grid : Nodes k m) (P Q : k[X])
    (hd : P.natDegree + Q.natDegree < m) (x y : A) :
    slope k m ((fun i : ℕ => P.eval (i : k) • x) * (fun i : ℕ => Q.eval (i : k) • y) : ℕ → A) =
      slope k m (fun i : ℕ => P.eval (i : k) • x) * (Q.eval ((0 : ℕ) : k) • y) +
      (P.eval ((0 : ℕ) : k) • x) * slope k m (fun i : ℕ => Q.eval (i : k) • y) := by
  have he : ((fun i : ℕ => P.eval (i : k) • x) * (fun i : ℕ => Q.eval (i : k) • y) : ℕ → A) =
      fun i : ℕ => (P * Q).eval (i : k) • (x * y) := by
    funext i
    rw [Pi.mul_apply, eval_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [he, slope_poly grid _ (lt_of_le_of_lt natDegree_mul_le hd),
    slope_poly grid P (by omega), slope_poly grid Q (by omega)]
  simp only [Nat.cast_zero, derivative_mul, eval_add, eval_mul, add_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm _ (Q.eval 0), mul_comm _ ((derivative Q).eval 0)]

/-- Product rule for low-degree paths, proved by bilinearity. -/
theorem slope_mul (grid : Nodes k m) {d e : ℕ} (h : d + e < m)
    {f g : ℕ → A} (hf : f ∈ paths k A d) (hg : g ∈ paths k A e) :
    slope k m (f * g) = slope k m f * g 0 + f 0 * slope k m g := by
  induction hf using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, Pi.add_apply, add_mul, add_mul]; ring
  | smul a b _ hb =>
    rw [smul_mul_assoc, map_smul, hb, map_smul, Pi.smul_apply, smul_add, smul_mul_assoc,
      smul_mul_assoc]
  | mem f hf =>
    obtain ⟨P, x, hp, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add, map_add, ha, hb, map_add, Pi.add_apply, mul_add, mul_add]; ring
    | smul a b _ hb =>
      rw [mul_smul_comm, map_smul, hb, map_smul, Pi.smul_apply, smul_add, mul_smul_comm,
        mul_smul_comm]
    | mem g hg =>
      obtain ⟨Q, y, hq, rfl⟩ := hg
      exact product_atom grid P Q (by omega) x y

/-- Reflection of the parameter reverses the derivative. This replaces the
formal logarithm identity in the middle degree of §5. -/
lemma slope_reflect (p : ℕ) [CharP k p] {d : ℕ} (hd : d < p)
    {f : ℕ → A} (hf : f ∈ paths k A d) :
    slope k p (fun i => f (p - i)) = -slope k p f := by
  induction hf using Submodule.span_induction with
  | zero => simp [slope]
  | add a b _ _ ha hb =>
    change slope k p ((fun i => a (p - i)) + (fun i => b (p - i))) = _
    rw [map_add, ha, hb, map_add, neg_add]
  | smul a b _ hb =>
    change slope k p (a • (fun i => b (p - i))) = _
    rw [map_smul, hb, map_smul, smul_neg]
  | mem f hf =>
    obtain ⟨P, x, hp, rfl⟩ := hf
    have he : slope k p (fun i : ℕ => P.eval ((p - i : ℕ) : k) • x) =
        slope k p (fun i => (P.comp (-X)).eval (i : k) • x) := by
      simp only [slope, LinearMap.coe_mk, AddHom.coe_mk]
      apply sum_congr rfl
      intro i hi
      rw [Nat.cast_sub (mem_range.mp hi).le, CharP.cast_eq_zero k p, zero_sub, eval_comp,
        eval_neg, eval_X]
    rw [he, slope_poly (nodes_prime p) _ (by simp [natDegree_comp]; omega),
      slope_poly (nodes_prime p) _ (by omega)]
    simp [derivative_comp, eval_comp]

end Monodromy.Interpolation
