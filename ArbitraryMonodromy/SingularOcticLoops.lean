module

public import ArbitraryMonodromy.SingularOcticCover
public import ArbitraryMonodromy.TwoOpenPaths

@[expose] public section

/-! Loops in the torus die in the quotient. Lift each coordinate to
the universal cover, straighten the resulting path, then use inversion
to fold the second half of the straight loop over its first half. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus TwoOpen CategoryTheory
open scoped unitInterval

abbrev R := Fin 4 → ℝ
def wrap : C(R,T) where
  toFun x i := x i
  continuous_toFun := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

lemma wrap_zero : wrap 0 = 0 := funext fun _ => AddCircle.coe_zero _
lemma wrap_sub (x y : R) : wrap (x-y) = wrap x - wrap y :=
  funext fun _ => AddCircle.coe_sub _ _ _

lemma quotient_neg (x : T) : q (-x) = q x := by
  symm
  exact q_eq.mpr ⟨4,by decide,rot_four x⟩

lemma lift_loop (p : Path (0:T) 0) :
    ∃ r : C(I,R), r 0 = 0 ∧ ∀ t, wrap (r t) = p t := by
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let a (i : Fin 4) : C(I,Base) :=
    ⟨fun t => p t i,(continuous_apply i).comp p.continuous⟩
  have ha (i : Fin 4) : a i 0 = ((0:ℝ):Base) :=
    (congrFun p.source i).trans (AddCircle.coe_zero _).symm
  let b i := cov.liftPath (a i) 0 (ha i)
  exact ⟨⟨fun t i => b i t,continuous_pi fun i => (b i).continuous⟩,
    funext fun i => cov.liftPath_zero (a i) 0 (ha i),
    fun t => funext fun i => congrFun (cov.liftPath_lifts (a i) 0 (ha i)) t⟩

def straight (v : R) (hv : wrap v = 0) : Path (q 0) (q 0) where
  toFun t := q (wrap (t.val • v))
  continuous_toFun := by fun_prop
  source' := by simp [wrap_zero]
  target' := by simp [hv]

lemma straighten (p : Path (0:T) 0) (r : C(I,R))
    (hr : r 0 = 0) (e : ∀ t, wrap (r t) = p t) (h : wrap (r 1) = 0) :
    (p.map q.continuous).Homotopic (straight (r 1) h) := by
  refine ⟨{
    toFun x := q (wrap ((1-x.1.val) • r x.2 + x.1.val • (x.2.val • r 1)))
    continuous_toFun := by fun_prop
    map_zero_left t := by simp [e]
    map_one_left t := by simp [straight]
    prop' := ?_
  }⟩
  intro t u hu
  rcases hu with rfl|hu
  · simp [hr,wrap_zero]
  · have eu : u = 1 := hu
    subst u
    simp [← add_smul,h]

lemma fold (v : R) (h : wrap v = 0) (t : I) :
    q (wrap ((min t.val (1-t.val)) • v)) = q (wrap (t.val • v)) := by
  rcases le_total t.val (1-t.val) with ht|ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht,sub_smul,one_smul,wrap_sub,h,zero_sub,quotient_neg]

lemma kill_straight (v : R) (h : wrap v = 0) :
    (straight v h).Homotopic (Path.refl (q 0)) := by
  refine ⟨{
    toFun x := q (wrap ((1-x.1.val) • (min x.2.val (1-x.2.val) • v)))
    continuous_toFun := by fun_prop
    map_zero_left t := by simpa [straight] using fold v h t
    map_one_left t := by simp [wrap_zero]
    prop' := ?_
  }⟩
  intro t u hu
  rcases hu with rfl|hu
  · simp [straight,wrap_zero]
  · have eu : u = 1 := hu
    subst u
    simp [straight,wrap_zero,h]

lemma kill (p : Path (0:T) 0) : arr (p.map q.continuous) = 𝟙 _ := by
  obtain ⟨r,hr,e⟩ := lift_loop p
  have h : wrap (r 1) = 0 := (e 1).trans p.target
  exact Quotient.sound ((straighten p r hr e h).trans (kill_straight _ h))

lemma unique {x : T} (p r : Path 0 x) :
    arr (p.map q.continuous) = arr (r.map q.continuous) := by
  apply (cancel_mono (arr (r.symm.map q.continuous))).mp
  rw [← comp,← comp,← Path.map_trans,← Path.map_trans,kill,kill]

end Monodromy.Singular.Octic
