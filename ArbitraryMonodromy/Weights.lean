module

public import ArbitraryMonodromy.Regular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Weighted calculations in §§2 and 4. We take degrees in ℤ. A negative degree component
vanishes because the weights are positive. This convention covers zero entries of a
column throughout division without any truncated subtraction.
-/

noncomputable section
namespace Monodromy
open MvPolynomial

variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {f g : MvPolynomial ι k} {d m : ℤ}

abbrev component (w : ι → ℤ) (m : ℤ) := weightedHomogeneousComponent (R := k) w m

lemma component_neg (hw : ∀ i, 0 < w i) (hm : m < 0) (f : S) :
    component w m f = 0 := by
  apply weightedHomogeneousComponent_eq_zero'
  intro a _
  apply ne_of_gt
  refine lt_of_lt_of_le hm ?_
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_nonneg fun i _ => smul_nonneg (Nat.zero_le _) (hw i).le

lemma component_mul (hf : IsWeightedHomogeneous w f d) (m : ℤ) (g : S) :
    component w m (f * g) = f * component w (m - d) g := by
  induction g using MvPolynomial.induction_on' with
  | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | monomial a r =>
    have h : IsWeightedHomogeneous w (monomial a r) (Finsupp.weight w a) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    by_cases hm : m = d + Finsupp.weight w a
    · subst m
      rw [add_sub_cancel_left, (hf.mul h).weightedHomogeneousComponent_same,
        h.weightedHomogeneousComponent_same]
    · rw [(hf.mul h).weightedHomogeneousComponent_ne _ hm,
        h.weightedHomogeneousComponent_ne _ (by omega), mul_zero]

lemma homogeneous_pderiv (hf : IsWeightedHomogeneous w f d) (i : ι) :
    IsWeightedHomogeneous w (pderiv i f) (d - w i) := by
  intro a ha
  rw [coeff_pderiv] at ha
  have he := hf (left_ne_zero_of_mul ha)
  rw [map_add, Finsupp.weight_single, one_smul] at he
  omega

/-- Homogeneity of an ideal in the component formulation. -/
def GradedIdeal (w : ι → ℤ) (J : Ideal S) : Prop :=
  ∀ ⦃g⦄, g ∈ J → ∀ m, component w m g ∈ J

lemma graded_bot (w : ι → ℤ) : GradedIdeal w (⊥ : Ideal S) := by
  rintro g hg m
  rw [Ideal.mem_bot] at hg
  simp [hg]

lemma GradedIdeal.cut {J : Ideal S} (hJ : GradedIdeal w J)
    (hf : IsWeightedHomogeneous w f d) : GradedIdeal w (Monodromy.cut J f) := by
  intro g hg m
  obtain ⟨a, ha⟩ := cut_iff.mp hg
  refine cut_iff.mpr ⟨component w (m - d) a, ?_⟩
  simpa only [map_sub, component_mul hf] using hJ ha m

/-- Truncating the equations remaining after the prefix J. -/
def thick (J : Ideal S) (fs : List S) (q : ℕ) :=
  Ideal.ofList (fs.map (· ^ q)) ⊔ J

@[simp] lemma thick_nil (J : Ideal S) (q : ℕ) : thick J [] q = J := by simp [thick]

lemma thick_cons (J : Ideal S) (f : S) (fs : List S) (q : ℕ) :
    thick J (f :: fs) q = cut (thick J fs q) (f ^ q) := by
  simp [thick, cut, sup_assoc]

lemma thick_cut (J : Ideal S) (f : S) (fs : List S) (q : ℕ) :
    thick (cut J f) fs q = cut (thick J fs q) f := by
  unfold thick cut
  exact sup_left_comm ..

variable {J : Ideal (MvPolynomial ι k)} {fs : List (MvPolynomial ι k)} {q : ℕ}

lemma GradedIdeal.thick (hJ : GradedIdeal w J)
    (hfs : ∀ a ∈ fs, ∃ d, IsWeightedHomogeneous w a d) (q : ℕ) :
    GradedIdeal w (Monodromy.thick J fs q) := by
  induction fs with
  | nil => simpa
  | cons a fs ih =>
    obtain ⟨d, ha⟩ := hfs a (by simp)
    rw [thick_cons]
    exact (ih (fun b hb => hfs b (List.mem_cons_of_mem _ hb))).cut (ha.pow _)

/-- Low homogeneous components see only the prefix. This is the uniqueness of
the relevant entries of the lift used in §4. -/
lemma low_mem (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (hfs : ∀ a ∈ fs, ∃ e, d ≤ e ∧ IsWeightedHomogeneous w a e)
    (hm : m < (q : ℤ) * d) (hg : IsWeightedHomogeneous w g m)
    (hin : g ∈ thick J fs q) : g ∈ J := by
  suffices ∀ b ∈ thick J fs q, component w m b ∈ J by
    simpa only [component, hg.weightedHomogeneousComponent_same] using this g hin
  clear hin hg
  induction fs with
  | nil => simp only [thick_nil]; exact fun _ hb => hJ hb m
  | cons a fs ih =>
    obtain ⟨e, he, ha⟩ := hfs a (by simp)
    intro b hb
    rw [thick_cons] at hb
    obtain ⟨c, hc⟩ := cut_iff.mp hb
    have hh := ih (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) _ hc
    have hneg : m - q • e < 0 := by
      rw [nsmul_eq_mul]
      exact sub_neg.mpr (lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left he (by omega)))
    simpa only [map_sub, component_mul (ha.pow q), component_neg hw hneg,
      mul_zero, sub_zero] using hh

variable [Fintype ι]

/-- Frobenius-twisted gradient paired with an *untwisted* column. -/
def row (q : ℕ) (f : S) (V : ι → S) : S := ∑ i, pderiv i f ^ q * V i

lemma row_var (hq : 0 < q) (i : ι) (V : ι → S) :
    row q (X i) V = V i := by
  classical
  simp [row, pderiv_X, Pi.single_apply, ite_pow, zero_pow hq.ne']

lemma row_degree {V : ι → S} {ρ : ℤ} (hf : IsWeightedHomogeneous w f d)
    (hV : ∀ i, IsWeightedHomogeneous w (V i) (q * w i - ρ)) :
    IsWeightedHomogeneous w (row q f V) (q * d - ρ) := by
  apply IsWeightedHomogeneous.sum
  intro i _
  convert ((homogeneous_pderiv hf i).pow q).mul (hV i) using 1
  rw [nsmul_eq_mul]
  ring

/-- Restrict the comparison of columns to the coordinates actually used by f. -/
lemma row_congr {V W : ι → S} {c : S} (hq : 0 < q)
    (h : ∀ i, pderiv i f ≠ 0 → V i - c * W i ∈ J) :
    row q f V - c * row q f W ∈ J := by
  rw [row, row, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  by_cases hi : pderiv i f = 0
  · simp [hi, zero_pow hq.ne']
  · convert J.mul_mem_left (pderiv i f ^ q) (h i hi) using 1
    ring

end Monodromy
