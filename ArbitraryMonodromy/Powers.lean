module

public import ArbitraryMonodromy.Series

@[expose] public section

/-!
Unconditional tests for Theorem 2. A product of truncated polynomial
algebras works over any field in which every truncation exponent is
nonzero. Each degree-zero derivation is diagonal on the variables.
-/

noncomputable section
namespace Monodromy.Powers
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {n : ι → ℕ} {w : ι → ℤ} {s : ℤ}

def ideal (k : Type*) [Field k] (n : ι → ℕ) : Ideal (MvPolynomial ι k) :=
  Ideal.span (Set.range fun i => X i ^ n i)

lemma mem {f : S} : f ∈ ideal k n ↔ ∀ m ∈ f.support, ∃ i, n i ≤ m i := by
  have H : Set.range (fun i => (X i : S) ^ n i) =
      (fun a => monomial a (1 : k)) '' (Set.range fun i => Finsupp.single i (n i)) := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, X_pow_eq_monomial]
  rw [ideal, H, mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

lemma generator (k : Type*) [Field k] (n : ι → ℕ) (i : ι) :
    X i ^ n i ∈ ideal k n := Ideal.subset_span ⟨i, rfl⟩

lemma proper (k : Type*) [Field k] (hn : ∀ i, 0 < n i) : ideal k n ≠ ⊤ := by
  intro h
  obtain ⟨i, hi⟩ := mem.mp ((Ideal.eq_top_iff_one _).mp h) 0 (by simp)
  exact (hn i).not_ge hi

lemma minimal (k : Type*) [Field k] (hn : ∀ i, 1 < n i) : Minimal (ideal k n) := by
  classical
  intro f hf i
  by_contra he
  obtain ⟨j, hj⟩ := mem.mp hf _ (mem_support_iff.mpr he)
  rw [Finsupp.single_apply] at hj
  have := hn j
  split at hj <;> omega

variable {D : Derivation k (MvPolynomial ι k ⧸ ideal k n) (MvPolynomial ι k ⧸ ideal k n)}
    {Y : ι → MvPolynomial ι k}

lemma annihilate (lift : Lifts D Y) (i : ι) (nz : (n i : k) ≠ 0) :
    X i ^ (n i - 1) * Y i ∈ ideal k n := by
  let I := ideal k n
  let q := Ideal.Quotient.mk I
  have h : q ((X i : S) ^ n i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (generator k n i)
  have e := congrArg D h
  rw [map_pow, D.leibniz_pow, map_zero, smul_eq_mul, ← Nat.cast_smul_eq_nsmul k] at e
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_mul, map_pow, lift i]
  exact (smul_eq_zero.mp e).resolve_left nz

lemma exponent (lift : Lifts D Y) (i : ι) (nz : (n i : k) ≠ 0)
    {a : ι →₀ ℕ} (ha : a ∈ (Y i).support) (small : ∀ j, a j < n j) : 1 ≤ a i := by
  have hn := mem.mp (annihilate lift i nz) (Finsupp.single i (n i - 1) + a)
  obtain ⟨j, hj⟩ := hn (by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp ha)
  rw [add_apply] at hj
  by_cases h : j = i
  · subst j
    rw [Finsupp.single_eq_same] at hj
    have := small i
    omega
  · rw [Finsupp.single_eq_of_ne h, zero_add] at hj
    exact False.elim ((small j).not_ge hj)

lemma diagonal (hw : ∀ i, 0 < w i) (nz : ∀ i, (n i : k) ≠ 0) (hs : 0 ≤ s)
    (lift : Lifts D Y) (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s)) (i : ι) :
    ∃ c : k, (0 < s → c = 0) ∧
      D (Ideal.Quotient.mk (ideal k n) (X i)) = c • Ideal.Quotient.mk (ideal k n) (X i) := by
  classical
  let e := Finsupp.single i (1 : ℕ)
  let c := (Y i).coeff e
  refine ⟨c, ?_, ?_⟩
  · intro hp
    by_contra hn
    have H := hy i (show (Y i).coeff e ≠ 0 from hn)
    unfold e at H
    rw [Finsupp.weight_single, one_smul] at H
    omega
  · rw [← lift i]
    change Ideal.Quotient.mkₐ k (ideal k n) _ = c • Ideal.Quotient.mkₐ k (ideal k n) _
    rw [← map_smul]
    apply Ideal.Quotient.eq.mpr
    apply mem.mpr
    intro a ha
    by_contra! hsmall
    rw [mem_support_iff] at ha
    change (Y i).coeff a - (c • monomial e (1 : k)).coeff a ≠ 0 at ha
    rw [smul_monomial, smul_eq_mul, mul_one, coeff_monomial] at ha
    by_cases he : a = e
    · subst a
      exact ha (by simp [e, c])
    rw [ite_eq_right he, sub_zero] at ha
    have le : e ≤ a := Finsupp.single_le_iff.mpr
      (exponent lift i (nz i) (mem_support_iff.mpr ha) hsmall)
    obtain ⟨b, hb⟩ := exists_add_of_le le
    have hn : b ≠ 0 := by intro h; rw [h, add_zero] at hb; exact he hb
    have H := hy i ha
    rw [hb, map_add, Finsupp.weight_single, one_smul] at H
    have := weight_pos hw hn
    omega

theorem negative (hw : ∀ i, 0 < w i) (nz : ∀ i, (n i : k) ≠ 0) (hs : 0 < s)
    (hD : HasShift w s D) : D = 0 := by
  obtain ⟨Y, lift, hy⟩ := hD.lifts
  apply lift.zero
  intro i
  obtain ⟨c, hc, he⟩ := diagonal hw nz hs.le lift hy i
  rw [← Ideal.Quotient.eq_zero_iff_mem, lift i, he, hc hs, zero_smul]

theorem nilpotent (hw : ∀ i, 0 < w i) (nz : ∀ i, (n i : k) ≠ 0)
    (nil : IsNilpotent D.toLinearMap) (hD : HasShift w 0 D) : D = 0 := by
  obtain ⟨Y, lift, hy⟩ := hD.lifts
  apply lift.zero
  intro i
  obtain ⟨c, _, he⟩ := diagonal hw nz le_rfl lift hy i
  rw [← Ideal.Quotient.eq_zero_iff_mem, lift i, he]
  let x := Ideal.Quotient.mk (ideal k n) (X i)
  have E (m : ℕ) : (D.toLinearMap ^ m) x = c ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, pow_succ, mul_smul]
      exact congrArg (fun z => c ^ m • z) he
  obtain ⟨m, hm⟩ := nil
  have e := (E m).symm
  rw [hm, LinearMap.zero_apply] at e
  rcases smul_eq_zero.mp e with h | h
  · rw [eq_zero_of_pow_eq_zero h, zero_smul]
  · change c • x = 0
    rw [h, smul_zero]

end Monodromy.Powers
