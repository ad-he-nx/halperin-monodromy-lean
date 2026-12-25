module

public import ArbitraryMonodromy.SingularDisk

@[expose] public section

/-! A continuous retraction of a prism onto its bottom and sides, with
a continuous time at which the deformation reaches each original point.
The time vanishes on the bottom and sides. This description allows the
unbased lifting property to preserve prescribed values on those faces. -/

noncomputable section
namespace Monodromy.Singular.Fib.Slide
open Convexity Finset
open scoped unitInterval
variable {n : ℕ}

abbrev Box (n : ℕ) := I × Delta n

def boundary (a : Box n) : Prop := a.1 = 0 ∨ ∃ i : Fin (n+1), a.2.weights i = 0

def factor (n : ℕ) : ℝ := 2 * (n+1 : ℕ)
lemma factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

def radius (a : Box n) : ℝ :=
  univ.inf' univ_nonempty (fun i => factor n * a.2.weights i)

lemma radius_le (a : Box n) (i : Fin (n+1)) :
    radius a ≤ factor n * a.2.weights i := inf'_le _ (mem_univ i)

lemma radius_nonneg (a : Box n) : 0 ≤ radius a :=
  le_inf' _ _ (fun i _ => mul_nonneg (factor_pos _).le (StdSimplex.weights_nonneg i))

lemma radius_continuous (n : ℕ) : Continuous (radius (n := n)) := by
  have e : radius (n := n) = univ.inf' univ_nonempty
      (fun i => fun a : Box n => factor n * a.2.weights i) := by
    funext a
    rw [Finset.inf'_apply]
    rfl
  rw [e]
  apply Continuous.finset_inf'
  intro i _
  exact continuous_const.mul ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)

def time (a : Box n) : I :=
  ⟨min (a.1:ℝ) (radius a),le_min (unitInterval.nonneg _) (radius_nonneg _),
    (min_le_left _ _).trans (unitInterval.le_one _)⟩

lemma time_continuous (n : ℕ) : Continuous (time (n := n)) :=
  ((continuous_subtypeVal.comp continuous_fst).min (radius_continuous n)).subtype_mk _

lemma time_zero (a : Box n) (ha : boundary a) : time a = 0 := by
  apply Subtype.ext
  apply le_antisymm _ (unitInterval.nonneg _)
  rcases ha with h|⟨i,hi⟩
  · exact (min_le_left _ _).trans (le_of_eq (congrArg Subtype.val h))
  · exact (min_le_right _ _).trans ((radius_le a i).trans (by rw [hi,mul_zero]))

def shift (p : I × Box n) : ℝ := max 0 ((time p.2:ℝ) - p.1)

lemma shift_continuous (n : ℕ) : Continuous (shift (n := n)) :=
  continuous_const.max ((continuous_subtypeVal.comp ((time_continuous n).comp continuous_snd)).sub
    (continuous_subtypeVal.comp continuous_fst))

lemma shift_nonneg (p : I × Box n) : 0 ≤ shift p := le_max_left _ _

lemma shift_le (p : I × Box n) : shift p ≤ (time p.2:ℝ) :=
  max_le (unitInterval.nonneg _) (sub_le_self _ (unitInterval.nonneg _))

lemma shift_le_first (p : I × Box n) : shift p ≤ (p.2.1:ℝ) :=
  (shift_le p).trans (min_le_left _ _)

lemma shift_le_weight (p : I × Box n) (i : Fin (n+1)) :
    shift p ≤ factor n * p.2.2.weights i :=
  (shift_le p).trans ((min_le_right _ _).trans (radius_le _ _))

def denom (p : I × Box n) : ℝ := factor n - (n+1 : ℕ) * shift p

lemma denom_pos (p : I × Box n) : 0 < denom p := by
  have le : shift p ≤ 1 := (shift_le p).trans (unitInterval.le_one _)
  unfold denom factor
  have hp : (0:ℝ) < (n+1 : ℕ) := by positivity
  linarith [mul_le_of_le_one_right hp.le le]

def slice (p : I × Box n) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i => (factor n * p.2.2.weights i - shift p) / denom p)
  nonneg i := div_nonneg (sub_nonneg.mpr (shift_le_weight p i)) (denom_pos p).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, (factor n * p.2.2.weights i - shift p) / denom p) = 1
    simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,
      StdSimplex.total_of_fintype,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (denom_pos p).ne'

lemma slice_continuous (n : ℕ) : Continuous (slice (n := n)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  have hs := shift_continuous n
  exact Continuous.div ((continuous_const.mul
    ((StdSimplex.continuous_weights_apply ℝ i).comp
      (continuous_snd.comp continuous_snd))).sub hs)
    (continuous_const.sub (continuous_const.mul hs)) (fun p => (denom_pos p).ne')

def run (n : ℕ) : C(I × Box n,Box n) where
  toFun p := (⟨(p.2.1:ℝ) - shift p,sub_nonneg.mpr (shift_le_first p),
    (sub_le_self _ (shift_nonneg p)).trans (unitInterval.le_one _)⟩,slice p)
  continuous_toFun := (((continuous_subtypeVal.comp
    (continuous_fst.comp continuous_snd)).sub (shift_continuous n)).subtype_mk _).prodMk
      (slice_continuous n)

lemma finish (a : Box n) : run n (time a,a) = a := by
  have h : shift (time a,a) = 0 := by simp [shift]
  apply Prod.ext
  · apply Subtype.ext
    change (a.1:ℝ) - shift (time a,a) = _
    rw [h,sub_zero]
  · apply StdSimplex.ext
    apply Finsupp.ext
    intro i
    change (factor n * a.2.weights i - shift (time a,a)) / denom (time a,a) = _
    rw [denom,h,mul_zero,sub_zero,sub_zero,mul_div_cancel_left₀ _ (factor_pos _).ne']

lemma fixed (a : Box n) (ha : boundary a) : run n (0,a) = a := by
  simpa only [time_zero a ha] using finish a

lemma start (a : Box n) : boundary (run n (0,a)) := by
  have h : shift (0,a) = (time a:ℝ) := by
    simp [shift,max_eq_right (unitInterval.nonneg _)]
  rcases le_total (a.1:ℝ) (radius a) with h₁|h₁
  · left
    apply Subtype.ext
    change (a.1:ℝ) - shift (0,a) = 0
    rw [h]
    exact sub_eq_zero.mpr (min_eq_left h₁).symm
  · right
    obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => factor n * a.2.weights i)
    refine ⟨i,?_⟩
    change (factor n * a.2.weights i - shift (0,a)) / denom (0,a) = 0
    rw [h,← hi,show (time a:ℝ) = radius a from min_eq_right h₁]
    change (radius a - radius a) / _ = 0
    rw [sub_self,zero_div]

end Monodromy.Singular.Fib.Slide
