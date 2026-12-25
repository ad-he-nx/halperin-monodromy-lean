module

public import ArbitraryMonodromy.Interpolation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-! Polynomial orbits and the nontrivial infinitesimal action of a unipotent
automorphism. This construction works in characteristic zero and on the prime grid. -/

noncomputable section
namespace Monodromy.Interpolation
open Polynomial Finset Module
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {m d : ℕ} {g : End k A} {x : A}

def orbit (g : End k A) (x : A) (i : ℕ) := (g ^ i) x

/-- The derivative at zero of the polynomial interpolating successive powers. -/
def logMap (m : ℕ) (g : End k A) : End k A where
  toFun x := slope k m (orbit g x)
  map_add' x y := by
    have e : orbit g (x + y) = orbit g x + orbit g y := by ext; simp [orbit]
    rw [e, map_add]
  map_smul' c x := by
    have e : orbit g (c • x) = c • orbit g x := by ext; simp [orbit]
    rw [e, map_smul]; rfl

lemma log_apply (m : ℕ) (g : End k A) (x : A) :
    logMap m g x = slope k m (orbit g x) := rfl

lemma orbit_zero (g : End k A) (x : A) : orbit g x 0 = x := by simp [orbit]

lemma orbit_expand (h : ((g - 1) ^ d) x = 0) (i : ℕ) :
    orbit g x i = ∑ j ∈ range d, (i.choose j : k) • ((g - 1) ^ j) x := by
  let N := g - 1
  have he : g = N + 1 := (sub_add_cancel _ _).symm
  unfold orbit
  conv_lhs => rw [he, (Commute.one_right N).add_pow, LinearMap.sum_apply]
  apply sum_congr_of_eq_on_inter
  · intro j _ hj
    have hd : d ≤ j := le_of_not_gt (mt mem_range.mpr hj)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [one_pow, mul_one, mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul,
      add_comm d, pow_add, mul_apply_eq_comp]
    change _ • (N ^ l) (((g - 1) ^ d) x) = _
    rw [h, map_zero, smul_zero]
  · intro j _ hj
    simp only [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  · intro j _ _
    rw [one_pow, mul_one, mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul,
      Nat.cast_smul_eq_nsmul]

lemma orbit_path (grid : Nodes k m) (hd : d ≤ m) (h : ((g - 1) ^ d) x = 0) :
    orbit g x ∈ paths k A (d - 1) := by
  have he : orbit g x = ∑ j ∈ range d,
      fun i : ℕ => (i.choose j : k) • ((g - 1) ^ j) x := by
    funext i
    rw [Finset.sum_apply]
    exact orbit_expand h i
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.subset_span
  have hlt := mem_range.mp hj
  refine ⟨C (j.factorial : k)⁻¹ * descPochhammer k j, ((g - 1) ^ j) x,
    le_trans (natDegree_C_mul_le _ _) (by rw [descPochhammer_natDegree]; omega), ?_⟩
  funext i
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (grid.factorial (hlt.trans_le hd))]

lemma log_commute (m : ℕ) (g : End k A) (x : A) :
    (g - 1) (logMap m g x) = logMap m g ((g - 1) x) := by
  change (g - 1) (∑ i ∈ range m, weight k m i • (g ^ i) x) =
    ∑ i ∈ range m, weight k m i • (g ^ i) ((g - 1) x)
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self,
    map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, pow_mul_comm']

lemma log_fixed (grid : Nodes k m) (hm : 0 < m) (h : (g - 1) x = 0) :
    logMap m g x = 0 := by
  have he : orbit g x = fun _ => x := by
    funext i
    rw [orbit_expand (d := 1) (by rwa [pow_one] : ((g - 1) ^ (1 : ℕ)) x = 0)]
    simp
  rw [log_apply, he, slope_const grid hm]

lemma log_linear (grid : Nodes k m) (hm : 1 < m) (h : (g - 1) ((g - 1) x) = 0) :
    logMap m g x = (g - 1) x := by
  have h2 : ((g - 1) ^ (2 : ℕ)) x = 0 := by rwa [pow_two, mul_apply_eq_comp]
  have he : orbit g x = (fun _ => x) + (fun i : ℕ => (i : k) • (g - 1) x) := by
    funext i
    rw [orbit_expand h2]
    simp [Finset.sum_range_succ]
  rw [log_apply, he, map_add, slope_const grid (by omega), slope_linear grid hm, zero_add]

lemma nil_on (grid : Nodes k m) (hm : 0 < m) (hx : ((g - 1) ^ d) x = 0) :
    (logMap m g ^ d) x = 0 := by
  induction d generalizing x with
  | zero => simpa
  | succ d ih =>
    rw [pow_succ, mul_apply_eq_comp] at hx
    rw [pow_succ', mul_apply_eq_comp]
    apply log_fixed grid hm
    have e (n : ℕ) : (g - 1) ((logMap m g ^ n) x) = (logMap m g ^ n) ((g - 1) x) := by
      induction n with
      | zero => simp
      | succ n he =>
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, log_commute, he]
    rw [e]
    exact ih hx

lemma log_nilpotent (grid : Nodes k m) (hm : 0 < m) (hg : IsNilpotent (g - 1)) :
    IsNilpotent (logMap m g) := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, LinearMap.ext fun x => nil_on grid hm ?_⟩
  rw [hn]; rfl

/-- On the second kernel of g−1 the derivative is g−1 itself. This suffices
for nonvanishing, avoiding a unit calculation in the truncated series ring. -/
theorem log_ne_zero (grid : Nodes k m) (hm : 1 < m)
    (hg : IsNilpotent (g - 1)) (hne : g ≠ 1) : logMap m g ≠ 0 := by
  intro hz
  have aux (n : ℕ) (y : A) (hy : ((g - 1) ^ n) y = 0) : (g - 1) y = 0 := by
    induction n generalizing y with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hy
      rw [hy, map_zero]
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp] at hy
      rw [← log_linear grid hm (ih _ hy), hz]
      rfl
  obtain ⟨n, hn⟩ := hg
  exact hne (sub_eq_zero.mp (LinearMap.ext fun y => aux n y (by rw [hn]; rfl)))

lemma orbit_mul (mul : ∀ a b, g (a * b) = g a * g b) (x y : A) :
    orbit g (x * y) = orbit g x * orbit g y := by
  funext i
  simp only [orbit, Pi.mul_apply]
  induction i with
  | zero => simp
  | succ i ih => simp only [pow_succ', mul_apply_eq_comp, ih, mul]

lemma log_leibniz (grid : Nodes k m) (mul : ∀ a b, g (a * b) = g a * g b)
    {a b : ℕ} (h : a - 1 + (b - 1) < m) {y : A}
    (hx : ((g - 1) ^ a) x = 0) (hy : ((g - 1) ^ b) y = 0) :
    logMap m g (x * y) = logMap m g x * y + x * logMap m g y := by
  rw [log_apply, orbit_mul mul, slope_mul grid h (orbit_path grid (by omega) hx)
    (orbit_path grid (by omega) hy), orbit_zero, orbit_zero]
  rfl

lemma log_mem (g : End k A) (m : ℕ) (V : Submodule k A) (hg : ∀ x ∈ V, g x ∈ V)
    (hx : x ∈ V) : logMap m g x ∈ V := by
  change ∑ i ∈ range m, weight k m i • (g ^ i) x ∈ V
  apply V.sum_mem
  intro i hi
  clear hi
  apply V.smul_mem
  induction i with
  | zero => simpa
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hg _ ih

/-- Characteristic-zero logarithm argument in Corollary 3. -/
theorem unipotent_derivation [CharZero k] (mul : ∀ a b, g (a * b) = g a * g b)
    (hg : IsNilpotent (g - 1)) (hne : g ≠ 1) :
    ∃ D : Derivation k A A, D ≠ 0 ∧ IsNilpotent D.toLinearMap ∧
      ∀ V : Submodule k A, (∀ a ∈ V, g a ∈ V) → ∀ a ∈ V, D a ∈ V := by
  obtain ⟨n, hn⟩ := hg
  let m := 2 * n + 2
  have grid := nodes_zero (k := k) m
  have hm : 1 < m := by unfold m; omega
  have rule : ∀ x y, logMap m g (x * y) = x • logMap m g y + y • logMap m g x := by
    intro x y
    rw [log_leibniz grid mul (a := n) (b := n) (by unfold m; omega)
      (by rw [hn]; rfl) (by rw [hn]; rfl), smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨Derivation.mk' _ rule, ?_, log_nilpotent grid (by omega) ⟨n, hn⟩,
    fun V hv _ hx => log_mem g m V hv hx⟩
  exact fun h => log_ne_zero grid hm ⟨n, hn⟩ hne (congrArg Derivation.toLinearMap h)

end Monodromy.Interpolation
