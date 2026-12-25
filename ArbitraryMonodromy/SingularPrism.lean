module

public import ArbitraryMonodromy.SingularHMap

@[expose] public section

/-! Prism triangulation. The ith top simplex switches time when vertex i
is repeated. The two order maps specify its space and time coordinates. -/

noncomputable section
namespace Monodromy.Singular.Prism
open Monodromy.LocalSystems.SimplexData Convexity
universe u v
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {n i j : ℕ}

def time (n i : ℕ) : Fin (n+2) →o Fin 2 where
  toFun x := ⟨if x.val ≤ i then 0 else 1, by split <;> omega⟩
  monotone' := by
    intro x y h
    simp only [Fin.le_def] at h ⊢
    split_ifs <;> omega

def space (n i : ℕ) : Fin (n+2) →o Fin (n+1) where
  toFun x := ⟨if x.val ≤ min i n then x.val else x.val-1, by split <;> omega⟩
  monotone' := by
    intro x y h
    simp only [Fin.le_def] at h ⊢
    split_ifs <;> omega

lemma time_val (n i : ℕ) (x : Fin (n+2)) :
    (time n i x).val = if x.val ≤ i then 0 else 1 := rfl
lemma space_val (n i : ℕ) (x : Fin (n+2)) :
    (space n i x).val = if x.val ≤ min i n then x.val else x.val-1 := rfl

lemma time_left (_hi : i ≤ n) (hj : j ≤ i) :
    (time (n+1) (i+1)).comp (omitAt (n+1) j) = time n i := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, time_val]
  split_ifs <;> omega

lemma space_left (hi : i ≤ n) (hj : j ≤ i) :
    (space (n+1) (i+1)).comp (omitAt (n+1) j) = (omitAt n j).comp (space n i) := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, space_val]
  split_ifs <;> omega

lemma time_right (_hi : i ≤ n) (hj : i < j) :
    (time (n+1) i).comp (omitAt (n+1) (j+1)) = time n i := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, time_val]
  split_ifs <;> omega

lemma space_right (hi : i ≤ n) (hj : i < j) :
    (space (n+1) i).comp (omitAt (n+1) (j+1)) = (omitAt n j).comp (space n i) := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, space_val]
  split_ifs <;> omega

lemma time_middle (n i : ℕ) :
    (time n i).comp (omitAt n (i+1)) = (time n (i+1)).comp (omitAt n (i+1)) := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, time_val]
  split_ifs <;> omega

lemma space_middle (hi : i ≤ n) (hj : i ≤ j) (hj' : j ≤ i+1) :
    (space n i).comp (omitAt n j) = OrderHom.id := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val, space_val]
  change _ = x.val
  split_ifs <;> omega

lemma time_start (n : ℕ) :
    (time n 0).comp (omitAt n 0) = OrderHom.const _ 1 := by
  ext x
  simp only [OrderHom.comp_coe,Function.comp_apply,omit_val,time_val]
  change _ = 1
  split_ifs <;> omega

lemma time_end (n : ℕ) :
    (time n n).comp (omitAt n (n+1)) = OrderHom.const _ 0 := by
  ext x
  simp only [OrderHom.comp_coe,Function.comp_apply,omit_val,time_val]
  change _ = 0
  split_ifs <;> omega

variable {f g : ContinuousMap X Y} (H : f.Homotopy g)

def prism (σ : Simplex X n) (i : ℕ) : Simplex Y (n+1) where
  toFun x := H (StdSimplex.homeomorphI (onDelta (time n i) x), σ (onDelta (space n i) x))
  continuous_toFun := by fun_prop

lemma left (σ : Simplex X (n+1)) (hi : i ≤ n) (hj : j ≤ i) :
    (prism H σ (i+1)).comp (onDelta (omitAt (n+1) j)) =
      prism H (σ.comp (onDelta (omitAt n j))) i := by
  have ht := onDelta_comp (time (n+1) (i+1)) (omitAt (n+1) j)
  have hs := onDelta_comp (space (n+1) (i+1)) (omitAt (n+1) j)
  rw [time_left hi hj] at ht
  rw [space_left hi hj,onDelta_comp] at hs
  apply ContinuousMap.ext; intro x
  change H (StdSimplex.homeomorphI (((onDelta _).comp _) x), σ (((onDelta _).comp _) x)) = _
  rw [← ht,← hs]
  rfl

lemma right (σ : Simplex X (n+1)) (hi : i ≤ n) (hj : i < j) :
    (prism H σ i).comp (onDelta (omitAt (n+1) (j+1))) =
      prism H (σ.comp (onDelta (omitAt n j))) i := by
  have ht := onDelta_comp (time (n+1) i) (omitAt (n+1) (j+1))
  have hs := onDelta_comp (space (n+1) i) (omitAt (n+1) (j+1))
  rw [time_right hi hj] at ht
  rw [space_right hi hj,onDelta_comp] at hs
  apply ContinuousMap.ext; intro x
  change H (StdSimplex.homeomorphI (((onDelta _).comp _) x), σ (((onDelta _).comp _) x)) = _
  rw [← ht,← hs]
  rfl

lemma middle (σ : Simplex X n) (hi : i < n) :
    (prism H σ i).comp (onDelta (omitAt n (i+1))) =
      (prism H σ (i+1)).comp (onDelta (omitAt n (i+1))) := by
  have ht := congrArg onDelta (time_middle n i)
  rw [onDelta_comp,onDelta_comp] at ht
  have hs := congrArg onDelta ((space_middle hi.le (Nat.le_succ i) le_rfl).trans
    (space_middle hi le_rfl (by omega)).symm)
  rw [onDelta_comp,onDelta_comp] at hs
  apply ContinuousMap.ext; intro x
  change H (StdSimplex.homeomorphI (((onDelta _).comp _) x), σ (((onDelta _).comp _) x)) = _
  rw [ht,hs]
  rfl

lemma start (σ : Simplex X n) :
    (prism H σ 0).comp (onDelta (omitAt n 0)) = g.comp σ := by
  have ht := onDelta_comp (time n 0) (omitAt n 0)
  rw [time_start] at ht
  have hs := onDelta_comp (space n 0) (omitAt n 0)
  rw [space_middle (Nat.zero_le _) le_rfl (by omega),onDelta_id] at hs
  apply ContinuousMap.ext; intro x
  change H (StdSimplex.homeomorphI (((onDelta _).comp _) x), σ (((onDelta _).comp _) x)) = _
  rw [← ht,← hs]
  change H (StdSimplex.homeomorphI (StdSimplex.map (fun _ => 1) x), σ x) = _
  rw [StdSimplex.map_const,StdSimplex.homeomorphI_single_one]
  exact H.map_one_left _

lemma stop (σ : Simplex X n) :
    (prism H σ n).comp (onDelta (omitAt n (n+1))) = f.comp σ := by
  have ht := onDelta_comp (time n n) (omitAt n (n+1))
  rw [time_end] at ht
  have hs := onDelta_comp (space n n) (omitAt n (n+1))
  rw [space_middle le_rfl (Nat.le_succ _) le_rfl,onDelta_id] at hs
  apply ContinuousMap.ext; intro x
  change H (StdSimplex.homeomorphI (((onDelta _).comp _) x), σ (((onDelta _).comp _) x)) = _
  rw [← ht,← hs]
  change H (StdSimplex.homeomorphI (StdSimplex.map (fun _ => 0) x), σ x) = _
  rw [StdSimplex.map_const,StdSimplex.homeomorphI_single_zero]
  exact H.map_zero_left _

end Monodromy.Singular.Prism
