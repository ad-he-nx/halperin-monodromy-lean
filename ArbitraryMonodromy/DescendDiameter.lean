module

public import ArbitraryMonodromy.DescendAffine

@[expose] public section

/-! The diameter of a simplex in the coordinate sup norm is controlled by its vertices. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {n m l : ℕ} {r : ℝ} {a b : Delta m} {v : Vert (Delta m) n}

def Close (a b : Delta m) (r : ℝ) : Prop :=
  ∀ j, |a.weights j - b.weights j| ≤ r

def Thin (v : Vert (Delta m) n) (r : ℝ) : Prop :=
  ∀ i j, Close (v i) (v j) r

lemma Close.symm (h : Close a b r) : Close b a r := by
  intro j
  rw [abs_sub_comm]
  exact h j

lemma Close.refl (a : Delta m) (hr : 0 ≤ r) : Close a a r := by
  intro j
  simpa using hr

lemma Close.affine_left (h : ∀ i, Close (v i) a r) (p : Delta n) :
    Close (affine v p) a r := by
  intro j
  rw [weights_affine]
  calc
    _ = |∑ i, p.weights i * ((v i).weights j - a.weights j)| := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,StdSimplex.total_of_fintype,one_mul]
    _ ≤ ∑ i, |p.weights i * ((v i).weights j - a.weights j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, p.weights i * r := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (p.nonneg i)]
      exact mul_le_mul_of_nonneg_left (h i j) (p.nonneg i)
    _ = r := by rw [← sum_mul,StdSimplex.total_of_fintype,one_mul]

lemma Thin.affine_close (h : Thin v r) (p q : Delta n) : Close (affine v p) (affine v q) r :=
  Close.affine_left (fun i => (Close.affine_left (fun j => h j i) q).symm) p

lemma any_thin (v : Vert (Delta m) n) : Thin v 1 := by
  have le (p : Delta m) (j : Fin (m+1)) : p.weights j ≤ 1 :=
    (single_le_sum (f := p.weights) (fun i _ => p.nonneg i) (mem_univ j)).trans_eq p.total_of_fintype
  intro i j t
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ((v j).nonneg t)).trans (le _ _),
    (sub_le_self _ ((v i).nonneg t)).trans (le _ _)⟩

def ratio (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹ * n

lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio n := by unfold ratio; positivity

lemma ratio_lt (n : ℕ) : ratio n < 1 := by
  rw [ratio,inv_mul_lt_iff₀ (by positivity),mul_one]
  exact lt_add_one _

lemma ratio_step (n : ℕ) : ratio n ≤ ratio (n+1) := by
  unfold ratio
  rw [inv_mul_le_iff₀ (by positivity),← mul_assoc,mul_comm _ (_⁻¹),mul_assoc,
    le_inv_mul_iff₀ (by positivity)]
  push_cast
  linarith

lemma Thin.bar_close (h : Thin v r) (i : Fin (n+1)) : Close (bar m n v) (v i) (ratio n * r) := by
  intro j
  rw [bar_weight,ratio,mul_assoc]
  have hp : 0 < (n:ℝ)+1 := by positivity
  calc
    _ = |((n:ℝ)+1)⁻¹ * ∑ a, ((v a).weights j - (v i).weights j)| := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one,mul_sub,inv_mul_cancel_left₀ hp.ne']
    _ ≤ ((n:ℝ)+1)⁻¹ * ∑ a, |(v a).weights j - (v i).weights j| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← add_sum_erase _ _ (mem_univ i),sub_self,abs_zero,zero_add]
      apply (sum_le_card_nsmul _ _ r (fun a _ => h a i j)).trans
      simp [card_erase_of_mem,nsmul_eq_mul]

end Monodromy.Singular.Subdivision
