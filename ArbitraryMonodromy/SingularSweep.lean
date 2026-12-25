module

public import ArbitraryMonodromy.SingularTail
public import ArbitraryMonodromy.SingularPrism

@[expose] public section

/-! On each prism simplex the capped tail sums agree with those of a
single monotone vertex map. This keeps the contraction inside the
simplicial pullback. -/

noncomputable section
namespace Monodromy.Singular.Sweep
open Convexity Finset Prism
variable {n p : ℕ}

lemma tail_time (x : Delta 1) : (StdSimplex.homeomorphI x : ℝ) = tail x 1 := by
  rw [StdSimplex.homeomorphI_apply_coe,tail,Fin.sum_univ_two]
  simp

lemma nested {α : Type} [LinearOrder α] (P Q : α → Prop)
    (hp : ∀ a b, a ≤ b → P a → P b) (hq : ∀ a b, a ≤ b → Q a → Q b) :
    (∀ a, P a → Q a) ∨ ∀ a, Q a → P a := by
  by_cases h : ∀ a, P a → Q a
  · exact Or.inl h
  · push Not at h
    obtain ⟨a,ha,ha'⟩ := h
    exact Or.inr fun b hb => (le_total a b).elim (fun e => hp a b e ha)
      (fun e => (ha' (hq b a e hb)).elim)

lemma sum_min (x : Delta n) (P Q : Fin (n+1) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hp : ∀ a b, a ≤ b → P a → P b) (hq : ∀ a b, a ≤ b → Q a → Q b) :
    min (∑ i, if P i then x.weights i else 0) (∑ i, if Q i then x.weights i else 0) =
      ∑ i, if P i ∧ Q i then x.weights i else 0 := by
  rcases nested P Q hp hq with h|h
  · rw [min_eq_left]
    · apply sum_congr rfl
      intro i _
      simp [and_iff_left_of_imp (h i)]
    · apply sum_le_sum
      intro i _
      by_cases hi : P i
      · simp [hi,h i hi]
      · simp only [ite_eq_right hi]
        split <;> simp
  · rw [min_eq_right]
    · apply sum_congr rfl
      intro i _
      simp [and_iff_right_of_imp (h i)]
    · apply sum_le_sum
      intro i _
      by_cases hi : Q i
      · simp [hi,h i hi]
      · simp only [ite_eq_right hi]
        split <;> simp

def vertices (f : Fin (n+1) →o Fin (p+1)) (i : ℕ) : Fin (n+2) →o Fin (p+1) where
  toFun j := if (time n i j).val = 0 then 0 else f (space n i j)
  monotone' := by
    intro a b hab
    have e := (time n i).monotone hab
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Fin.zero_le _
    · omega
    · exact f.monotone ((space n i).monotone hab)

theorem prism (f : Fin (n+1) →o Fin (p+1)) (i : ℕ) (x : Delta (n+1)) :
    sweep (StdSimplex.homeomorphI (onDelta (time n i) x))
      (onDelta f (onDelta (space n i) x)) = onDelta (vertices f i) x := by
  apply sweep_eq
  intro j
  change cap _ (((onDelta f).comp (onDelta _)) x) _ = _
  rw [cap_succ,← onDelta_comp,tail_time,tail_map,tail_map,tail_map]
  rw [sum_min x (fun a => 1 ≤ (time n i a).val)
    (fun a => j+1 ≤ ((f.comp (space n i)) a).val)
    (fun a b e h => Nat.le_trans h ((time n i).monotone e))
    (fun a b e h => Nat.le_trans h ((f.comp (space n i)).monotone e))]
  apply sum_congr rfl
  intro a _
  change (if 1 ≤ (time n i a).val ∧ j+1 ≤ (f (space n i a)).val then _ else _) =
    if j+1 ≤ (if (time n i a).val = 0 then (0 : Fin (p+1)) else f (space n i a)).val
      then _ else _
  split_ifs <;> first | rfl | (simp only [Fin.val_zero] at *; omega) | omega

end Monodromy.Singular.Sweep
