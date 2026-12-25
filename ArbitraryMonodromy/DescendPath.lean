module

public import ArbitraryMonodromy.ScalarRestriction
public import ArbitraryMonodromy.DescendDegeneracy

@[expose] public section

/-! A scalar singular one-cocycle adds along concatenated paths.
Consequently a class vanishes as soon as its values on loops based at
a single point vanish. -/

noncomputable section
namespace Monodromy.Singular.Scalar
open LocalSystems.SimplexData Convexity
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {x y z : X}

abbrev tri (i : ℕ) := onDelta (omitAt 1 i)
abbrev left := onDelta (repeatAt 1 1 le_rfl)
abbrev right := onDelta (repeatAt 1 0 (by decide))

lemma left_zero (p : Delta 1) : left (tri 0 p) = StdSimplex.single 1 := by
  change (left.comp (tri 0)) p = _
  rw [left,tri,← onDelta_comp,show (repeatAt 1 1 le_rfl).comp (omitAt 1 0) = OrderHom.const _ 1 by
    ext i; fin_cases i <;> rfl]
  exact StdSimplex.map_const p 1

lemma left_one (p : Delta 1) : left (tri 1 p) = p := by
  change (left.comp (tri 1)) p = _
  rw [left,tri,← onDelta_comp,show (repeatAt 1 1 le_rfl).comp (omitAt 1 1) = OrderHom.id by
    ext i; fin_cases i <;> rfl,onDelta_id]
  rfl

lemma left_two (p : Delta 1) : left (tri 2 p) = p := by
  change (left.comp (tri 2)) p = _
  rw [left,tri,← onDelta_comp,show (repeatAt 1 1 le_rfl).comp (omitAt 1 2) = OrderHom.id by
    ext i; fin_cases i <;> rfl,onDelta_id]
  rfl

lemma right_zero (p : Delta 1) : right (tri 0 p) = p := by
  change (right.comp (tri 0)) p = _
  rw [right,tri,← onDelta_comp,show (repeatAt 1 0 (by decide)).comp (omitAt 1 0) = OrderHom.id by
    ext i; fin_cases i <;> rfl,onDelta_id]
  rfl

lemma right_one (p : Delta 1) : right (tri 1 p) = p := by
  change (right.comp (tri 1)) p = _
  rw [right,tri,← onDelta_comp,show (repeatAt 1 0 (by decide)).comp (omitAt 1 1) = OrderHom.id by
    ext i; fin_cases i <;> rfl,onDelta_id]
  rfl

lemma right_two (p : Delta 1) : right (tri 2 p) = StdSimplex.single 0 := by
  change (right.comp (tri 2)) p = _
  rw [right,tri,← onDelta_comp,show (repeatAt 1 0 (by decide)).comp (omitAt 1 2) = OrderHom.const _ 0 by
    ext i; fin_cases i <;> rfl]
  exact StdSimplex.map_const p 0

abbrev eval (c : Z k X 1) (σ : Simplex X 1) : k := c.val σ

lemma triangle (c : Z k X 1) (σ : Simplex X 2) :
    eval c (σ.comp (tri 1)) = eval c (σ.comp (tri 2)) + eval c (σ.comp (tri 0)) := by
  let a : co k X 1 := c.val
  have he : d a σ = 0 := congrFun c.property σ
  simp only [d,ordinaryD_apply,Finset.sum_range_succ,Finset.sum_empty,Finset.range_zero,
    zero_add,pow_zero,pow_one,one_smul,neg_one_smul,show (1:ℕ)+1 = 2 from rfl,neg_one_sq] at he
  change a (σ.comp (tri 0)) + -a (σ.comp (tri 1)) + a (σ.comp (tri 2)) = 0 at he
  change a (σ.comp (tri 1)) = a (σ.comp (tri 2)) + a (σ.comp (tri 0))
  have h (x y z : k) (h : x + -y + z = 0) : y = z + x := by
    rw [← sub_eq_zero,← neg_eq_zero.mpr h]; abel
  exact h _ _ _ he

def joinTriangle (f : Path x y) (g : Path y z) : Simplex X 2 where
  toFun p := (f.trans g).extend (((StdSimplex.homeomorphI (left p) : ℝ) +
    StdSimplex.homeomorphI (right p))/2)
  continuous_toFun := by fun_prop

lemma join_zero (f : Path x y) (g : Path y z) :
    (joinTriangle f g).comp (tri 0) = asSimplex g := by
  apply ContinuousMap.ext
  intro p
  let t := StdSimplex.homeomorphI p
  change (f.trans g).extend (((StdSimplex.homeomorphI (left (tri 0 p)) : ℝ) +
    StdSimplex.homeomorphI (right (tri 0 p)))/2) = g t
  rw [left_zero,right_zero,StdSimplex.homeomorphI_single_one,show ((1 : unitInterval) : ℝ) = 1 from rfl,
    Path.extend_trans_of_half_le _ _ (by linarith [unitInterval.nonneg t]),
    show 2*((1+(t:ℝ))/2)-1 = t by ring,Path.extend_apply]

lemma join_one (f : Path x y) (g : Path y z) :
    (joinTriangle f g).comp (tri 1) = asSimplex (f.trans g) := by
  apply ContinuousMap.ext
  intro p
  let t := StdSimplex.homeomorphI p
  change (f.trans g).extend (((StdSimplex.homeomorphI (left (tri 1 p)) : ℝ) +
    StdSimplex.homeomorphI (right (tri 1 p)))/2) = (f.trans g) t
  rw [left_one,right_one,show ((t:ℝ)+t)/2 = t by ring,Path.extend_apply]

lemma join_two (f : Path x y) (g : Path y z) :
    (joinTriangle f g).comp (tri 2) = asSimplex f := by
  apply ContinuousMap.ext
  intro p
  let t := StdSimplex.homeomorphI p
  change (f.trans g).extend (((StdSimplex.homeomorphI (left (tri 2 p)) : ℝ) +
    StdSimplex.homeomorphI (right (tri 2 p)))/2) = f t
  rw [left_two,right_two,StdSimplex.homeomorphI_single_zero,show ((0 : unitInterval) : ℝ) = 0 from rfl,
    Path.extend_trans_of_le_half _ _ (by linarith [unitInterval.le_one t]),
    show 2*(((t:ℝ)+0)/2) = t by ring,Path.extend_apply]

lemma concatenate (c : Z k X 1) (f : Path x y) (g : Path y z) :
    eval c (asSimplex (f.trans g)) = eval c (asSimplex f) + eval c (asSimplex g) := by
  have he := triangle c (joinTriangle f g)
  rwa [join_zero,join_one,join_two] at he

end Monodromy.Singular.Scalar
