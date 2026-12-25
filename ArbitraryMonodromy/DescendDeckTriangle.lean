module

public import ArbitraryMonodromy.DescendDeckTurn

@[expose] public section

/-! A based path homotopy from one edge to the concatenation of the
other two fills the triangle. The quotient below collapses the two
ends of a square, avoiding a discontinuous choice of a time coordinate
at the endpoints of the homotopy. -/

noncomputable section
namespace Monodromy.Singular.Deck.Triangle
open Scalar Convexity
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {x y z : X}

def width (t : I) := min (t : ℝ) (1-t)

lemma width_nonnegative (t : I) : 0 ≤ width t :=
  le_min t.property.1 (sub_nonneg.mpr t.property.2)

abbrev Region := {p : I × ℝ // 0 ≤ p.2 ∧ p.2 ≤ width p.1}

def collapse : C(I × I, Region) where
  toFun p := ⟨(p.2,(p.1:ℝ)*width p.2),mul_nonneg p.1.property.1 (width_nonnegative _),
    mul_le_of_le_one_left (width_nonnegative _) p.1.property.2⟩
  continuous_toFun := by unfold width; fun_prop

theorem collapse_map : Topology.IsQuotientMap collapse := by
  refine .of_surjective_continuous ?_ collapse.continuous
  rintro ⟨⟨t,a⟩,ha,h⟩
  change 0 ≤ a at ha
  change a ≤ width t at h
  rcases (width_nonnegative t).eq_or_lt with he|he
  · exact ⟨(0,t),Subtype.ext (Prod.ext rfl (by
      change ((0:I):ℝ)*width t = a
      rw [show ((0:I):ℝ) = 0 from rfl,zero_mul]; linarith))⟩
  let u : I := ⟨a/width t,div_nonneg ha he.le,(div_le_one he).mpr h⟩
  exact ⟨(u,t),Subtype.ext (Prod.ext rfl (div_mul_cancel₀ _ he.ne'))⟩

def avg (u v : I) : I := ⟨((u:ℝ)+v)/2,by
  constructor
  · linarith [u.property.1,v.property.1]
  · linarith [u.property.2,v.property.2]⟩

def coord : C(I × I,Region) where
  toFun p := ⟨(avg p.1 p.2, max 0 (((p.1:ℝ)-p.2)/2)), le_max_left _ _,
    max_le (width_nonnegative _) (by
      unfold width avg
      dsimp
      apply le_min
      · linarith [p.2.property.1]
      · linarith [p.1.property.2])⟩
  continuous_toFun := by unfold avg; fun_prop

lemma coord_diag (t : I) : coord (t,t) = collapse (0,t) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change ((t:ℝ)+t)/2 = t
    ring
  · change max 0 (((t:ℝ)-t)/2) = ((0:I):ℝ)*width t
    simp

lemma coord_top (t : I) : coord (1,t) = collapse (1,avg 1 t) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change max 0 ((((1:I):ℝ)-t)/2) = ((1:I):ℝ)*width (avg 1 t)
  simp only [show ((1:I):ℝ) = 1 from rfl,one_mul,width,avg]
  rw [max_eq_right (by linarith [t.property.2]),min_eq_right (by linarith [t.property.1])]
  ring

lemma coord_bot (t : I) : coord (t,0) = collapse (1,avg t 0) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change max 0 (((t:ℝ)-(0:I))/2) = ((1:I):ℝ)*width (avg t 0)
  simp only [show ((1:I):ℝ) = 1 from rfl,one_mul,width,avg,show ((0:I):ℝ) = 0 from rfl]
  rw [max_eq_right (by linarith [t.property.1]),min_eq_left (by linarith [t.property.2])]
  ring

variable {p : Path x y} {q : Path y z} {r : Path x z} (F : r.Homotopy (p.trans q))

lemma factors : Function.FactorsThrough F.toContinuousMap collapse := by
  rintro ⟨u,t⟩ ⟨v,t'⟩ h
  obtain rfl : t = t' := congrArg (fun z => z.val.1) h
  have he : (u:ℝ)*width t = (v:ℝ)*width t := congrArg (fun z => z.val.2) h
  by_cases hw : width t = 0
  · rcases min_choice (t:ℝ) (1-t) with e|e
    · obtain rfl : t = 0 := Subtype.ext (e.symm.trans hw)
      exact (F.source _).trans (F.source _).symm
    · obtain rfl : t = 1 := Subtype.ext (sub_eq_zero.mp (e.symm.trans hw)).symm
      exact (F.target _).trans (F.target _).symm
  obtain rfl : u = v := Subtype.ext (mul_right_cancel₀ hw he)
  rfl

def descend : C(Region,X) := collapse_map.lift F.toContinuousMap (factors F)

lemma descend_apply (u t : I) : descend F (collapse (u,t)) = F (u,t) :=
  DFunLike.congr_fun (collapse_map.lift_comp F.toContinuousMap (factors F)) (u,t)

def fill : Simplex X 2 where
  toFun a := descend F (coord (StdSimplex.homeomorphI (Scalar.left a),
    StdSimplex.homeomorphI (Scalar.right a)))
  continuous_toFun := by fun_prop

lemma fill_one : (fill F).comp (tri 1) = asSimplex r := by
  apply ContinuousMap.ext
  intro t
  change descend F (coord (StdSimplex.homeomorphI (Scalar.left (tri 1 t)),
    StdSimplex.homeomorphI (Scalar.right (tri 1 t)))) = _
  rw [left_one,right_one,coord_diag,descend_apply]
  exact F.apply_zero _

lemma fill_zero : (fill F).comp (tri 0) = asSimplex q := by
  apply ContinuousMap.ext
  intro t
  change descend F (coord (StdSimplex.homeomorphI (Scalar.left (tri 0 t)),
    StdSimplex.homeomorphI (Scalar.right (tri 0 t)))) = _
  rw [left_zero,right_zero,StdSimplex.homeomorphI_single_one,coord_top,descend_apply,F.apply_one]
  let a := StdSimplex.homeomorphI t
  change (p.trans q) (avg 1 a) = q a
  rw [←Path.extend_apply]
  change (p.trans q).extend ((1+(a:ℝ))/2) = _
  rw [Path.extend_trans_of_half_le _ _ (by linarith [a.property.1]),
    show 2*((1+(a:ℝ))/2)-1 = a by ring,Path.extend_apply]

lemma fill_two : (fill F).comp (tri 2) = asSimplex p := by
  apply ContinuousMap.ext
  intro t
  change descend F (coord (StdSimplex.homeomorphI (Scalar.left (tri 2 t)),
    StdSimplex.homeomorphI (Scalar.right (tri 2 t)))) = _
  rw [left_two,right_two,StdSimplex.homeomorphI_single_zero,coord_bot,descend_apply,F.apply_one]
  let a := StdSimplex.homeomorphI t
  change (p.trans q) (avg a 0) = p a
  rw [←Path.extend_apply]
  change (p.trans q).extend (((a:ℝ)+0)/2) = _
  rw [Path.extend_trans_of_le_half _ _ (by linarith [a.property.2]),
    show 2*(((a:ℝ)+0)/2) = a by ring,Path.extend_apply]

end Monodromy.Singular.Deck.Triangle
