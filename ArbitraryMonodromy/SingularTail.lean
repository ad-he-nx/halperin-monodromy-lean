module

public import ArbitraryMonodromy.SingularContract

@[expose] public section

/-! A contraction of an ordered simplex to its first vertex, linear on
each cell of the prism triangulation. We use tail sums of barycentric
coordinates. At parameter s each noninitial tail sum is capped at s. -/

noncomputable section
namespace Monodromy.Singular.Sweep
open Convexity Finset
open scoped unitInterval
variable {n m : ℕ}

def tail (x : Delta n) (j : ℕ) : ℝ := ∑ i, if j ≤ i.val then x.weights i else 0

lemma tail_zero (x : Delta n) : tail x 0 = 1 := by simp [tail]

lemma tail_last (x : Delta n) : tail x (n+1) = 0 := by
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (not_le_of_gt i.isLt)

lemma tail_diff (x : Delta n) (i : Fin (n+1)) :
    tail x i - tail x (i.val+1) = x.weights i := by
  simp only [tail,← sum_sub_distrib]
  rw [← show (∑ j, if j = i then x.weights j else 0) = x.weights i by simp]
  apply sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j
    simp
  rw [ite_eq_right e]
  have h : i.val ≠ j.val := fun h => e (Fin.ext h.symm)
  split_ifs <;> first | omega | exact sub_self _

lemma tail_le (x : Delta n) (j : ℕ) : tail x j ≤ 1 := by
  rw [← x.total_of_fintype]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact StdSimplex.weights_nonneg _

lemma tail_nonneg (x : Delta n) (j : ℕ) : 0 ≤ tail x j := by
  apply sum_nonneg
  intro i _
  split
  · exact StdSimplex.weights_nonneg _
  · exact le_rfl

lemma tail_first (n j : ℕ) : tail (first n) (j+1) = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases h : i = 0
  · subst i; simp
  simp [first,StdSimplex.single,h]

lemma tail_map (f : Fin (n+1) →o Fin (m+1)) (x : Delta n) (j : ℕ) :
    tail (onDelta f x) j = ∑ i, if j ≤ (f i).val then x.weights i else 0 := by
  let h := fun (i : Fin (m+1)) (v : ℝ) => if j ≤ i.val then v else 0
  have hz (i) : h i 0 = 0 := by simp [h]
  have ha (i) (a b) : h i (a+b) = h i a + h i b := by unfold h; split <;> simp
  have e := Finsupp.sum_mapDomain_index (f := ⇑f) (s := x.weights) hz ha
  rw [Finsupp.sum_fintype _ h hz,Finsupp.sum_fintype _ _ (fun i => hz (f i))] at e
  exact e

lemma tail_continuous (n j : ℕ) : Continuous (fun x : Delta n => tail x j) := by
  apply continuous_finsetSum
  intro i _
  by_cases h : j ≤ i.val
  · simp only [ite_eq_left h]
    exact StdSimplex.continuous_weights_apply _ _
  · simp only [ite_eq_right h]
    exact continuous_const

def cap (s : I) (x : Delta n) (j : ℕ) : ℝ :=
  if j = 0 then 1 else min (s:ℝ) (tail x j)

lemma cap_zero (s : I) (x : Delta n) : cap s x 0 = 1 := rfl
lemma cap_succ (s : I) (x : Delta n) (j : ℕ) :
    cap s x (j+1) = min (s:ℝ) (tail x (j+1)) := rfl

lemma cap_diff_nonneg (s : I) (x : Delta n) (i : Fin (n+1)) :
    0 ≤ cap s x i - cap s x (i.val+1) := by
  apply sub_nonneg.mpr
  rw [cap_succ,cap]
  split
  · exact (min_le_left _ _).trans (unitInterval.le_one _)
  · exact min_le_min le_rfl (sub_nonneg.mp
      ((tail_diff x i).symm ▸ (StdSimplex.weights_nonneg (w := x) i)))

lemma cap_continuous (n j : ℕ) :
    Continuous (fun p : I × Delta n => cap p.1 p.2 j) := by
  unfold cap
  by_cases hj : j = 0
  · simp only [ite_eq_left hj]; exact continuous_const
  · simp only [ite_eq_right hj]
    exact (continuous_subtypeVal.comp continuous_fst).min
      ((tail_continuous _ _).comp continuous_snd)

def sweep (s : I) (x : Delta n) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i : Fin (n+1) => cap s x i - cap s x (i.val+1))
  nonneg i := by simpa using cap_diff_nonneg s x i
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i : Fin (n+1), (cap s x i - cap s x (i.val+1))) = 1
    rw [Fin.sum_univ_eq_sum_range (fun i => cap s x i - cap s x (i+1)),
      sum_range_sub',cap_zero,cap_succ,tail_last,min_eq_right (unitInterval.nonneg _),sub_zero]

lemma sweep_eq (s : I) (x y : Delta n) (e : ∀ j, cap s x (j+1) = tail y (j+1)) :
    sweep s x = y := by
  have H (j : ℕ) : cap s x j = tail y j := by
    cases j with
    | zero => rw [cap_zero,tail_zero]
    | succ j => exact e j
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  change cap s x i - cap s x (i.val+1) = y.weights i
  rw [H,H,tail_diff]

lemma sweep_continuous (n : ℕ) : Continuous (fun p : I × Delta n => sweep p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  exact (cap_continuous n i).sub (cap_continuous n (i.val+1))

def contraction (n : ℕ) : Fib.Contraction (first n) where
  run := ⟨fun p => sweep (unitInterval.symm p.1) p.2,
    (sweep_continuous n).comp (show Continuous (fun p : I × Delta n =>
        (unitInterval.symm p.1,p.2)) by fun_prop)⟩
  start x := by
    apply sweep_eq
    intro j
    rw [cap_succ,unitInterval.symm_zero]
    exact min_eq_right (tail_le _ _)
  stop x := by
    apply sweep_eq
    intro j
    rw [cap_succ,unitInterval.symm_one,tail_first]
    exact min_eq_left (tail_nonneg _ _)
  fixed s := by
    apply sweep_eq
    intro j
    rw [cap_succ,tail_first,min_eq_right (unitInterval.nonneg _)]

end Monodromy.Singular.Sweep
