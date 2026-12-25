module

public import ArbitraryMonodromy.SingularOcticBlock
public import ArbitraryMonodromy.SingularCells

@[expose] public section

/-! Characteristic maps for the orbit cells. Coordinates outside the
active set have value zero in the parameter cube. On its boundary at
least one active coordinate reaches the endpoints and drops dimension. -/

noncomputable section
namespace Monodromy.Singular.Octic.Cube
open MappingTorus Set Metric
variable (l : Block)

abbrev Box (l : Block) := Fin (degree l) → ℝ

def num : axes l ≃ Fin (degree l) := (axes l).equivFin

def param (t : Box l) (i : Fin 4) : ℝ :=
  if h : i ∈ axes l then t (num l ⟨i,h⟩) else 0

lemma active_param (t : Box l) (i : axes l) : param l t i.val = t (num l i) := by
  rw [param,dite_eq_left i.property]

def cell : C(Box l,T) where
  toFun t i := atAxis (l i) (param l t i)
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply (atAxis_continuous (l i)).comp
    by_cases h : i ∈ axes l
    · simp only [param,dite_eq_left h]
      exact continuous_apply _
    · simp only [param,dite_eq_right h]
      exact continuous_const

def chart : C(Box l,X) := q.comp (cell l)

lemma param_lt {t : Box l} (ht : t ∈ ball 0 1) (i : Fin 4) : |param l t i| < 1 := by
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one] at ht
  rw [param]
  split
  · exact (Real.norm_eq_abs _).symm.trans_lt (ht _)
  · norm_num

lemma code_cell {t : Box l} (ht : t ∈ ball 0 1) : code (cell l t) = l :=
  funext fun i => tag_at _ (param_lt l ht i)

lemma chart_onto {x : T} (h : code x = l) : q x ∈ chart l '' ball 0 1 := by
  let t : Box l := fun j => read (x ((num l).symm j).val)
  have he (i : axes l) : t (num l i) = read (x i.val) := by
    dsimp [t]
    rw [Equiv.symm_apply_apply]
  refine ⟨t,?_,congrArg q ?_⟩
  · rw [mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
    intro j
    rw [Real.norm_eq_abs]
    apply read_small
    change active (code x ((num l).symm j).val)
    rw [h]
    exact (axis l _).mp ((num l).symm j).property
  · ext i
    change atAxis (l i) (param l t i) = x i
    have hu : atAxis (l i) (read (x i)) = x i :=
      (congrArg (fun s => atAxis s (read (x i))) (congrFun h.symm i)).trans (at_read (x i))
    by_cases hi : i ∈ axes l
    · rw [param,dite_eq_left hi,he,hu]
    · exact (inactive (Bool.eq_false_iff.mpr (mt (axis l i).mpr hi)) _ _).trans hu

lemma interior : chart l '' ball 0 1 = stratum l := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨cell l t,code_cell l ht,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact chart_onto l hx

lemma read_cell {t : Box l} (ht : t ∈ ball 0 1) (i : axes l) :
    read (cell l t i.val) = t (num l i) :=
  (read_at ((axis l _).mp i.property) (param_lt l ht i.val)).trans (active_param l t i)

lemma inj_on : Set.InjOn (chart l) (ball 0 1) := by
  intro t ht u hu e
  have he : cell l t = cell l u :=
    injective e ((code_cell l ht).trans (code_cell l hu).symm)
  funext j
  obtain ⟨i,rfl⟩ := (num l).surjective j
  rw [← read_cell l ht,← read_cell l hu,he]

lemma param_end {t : Box l} (ht : t ∈ sphere 0 1) :
    ∃ i : axes l, |param l t i.val| = 1 := by
  rw [mem_sphere,dist_zero_right] at ht
  obtain ⟨j,hj⟩ : ∃ j, ¬‖t j‖ < 1 := by
    by_contra! h
    exact (ne_of_lt ((pi_norm_lt_iff zero_lt_one).mpr h)) ht
  obtain ⟨i,rfl⟩ := (num l).surjective j
  refine ⟨i,?_⟩
  rw [active_param,← Real.norm_eq_abs]
  exact le_antisymm ((norm_le_pi_norm _ _).trans_eq ht) (not_lt.mp hj)

lemma boundary (t : Box l) (ht : t ∈ sphere 0 1) : dim (chart l t) < degree l := by
  change (axes (code (cell l t))).card < (axes l).card
  apply Finset.card_lt_card
  rw [Finset.ssubset_def]
  constructor
  · intro i hi
    by_contra h
    have hc : active (tag (atAxis (l i) (param l t i))) := (axis _ _).mp hi
    rw [param,dite_eq_right h,tag_at _ (by norm_num : |(0:ℝ)| < 1)] at hc
    exact h ((axis _ _).mpr hc)
  · intro h
    obtain ⟨i,hi⟩ := param_end l ht
    have hc : active (tag (atAxis (l i.val) (param l t i.val))) := (axis _ _).mp (h i.property)
    rw [edge_end _ hi] at hc
    contradiction

end Monodromy.Singular.Octic.Cube
