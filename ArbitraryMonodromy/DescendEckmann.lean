module

public import ArbitraryMonodromy.DescendAverageRow

@[expose] public section

/-! The two concatenations of double loops satisfy interchange.
Their unit homotopies give homotopies between left and right translations. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b : X}

lemma mul_homotopic {p q r s : C(Y,O b)} (f : p.Homotopic r) (g : q.Homotopic s) :
    (mul p q).Homotopic (mul r s) := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact ⟨{
    toFun t := (f t).trans (g t)
    continuous_toFun := Path.continuous_trans.comp (f.continuous.prodMk g.continuous)
    map_zero_left y := congrArg₂ Path.trans (f.map_zero_left y) (g.map_zero_left y)
    map_one_left y := congrArg₂ Path.trans (f.map_one_left y) (g.map_one_left y) }⟩

lemma simple [SimplyConnectedSpace X] (b : X) : Central b := by
  intro p
  have hp := SimplyConnectedSpace.paths_homotopic p (Path.refl b)
  have hc : (ContinuousMap.const (O b) p).Homotopic (ContinuousMap.const _ (Path.refl b)) := by
    obtain ⟨F⟩ := hp
    exact ⟨{
      toFun t := F.eval t.1
      continuous_toFun := (show Continuous F.eval from Path.continuous_uncurry_iff.mp F.continuous).comp continuous_fst
      map_zero_left _ := F.eval_zero
      map_one_left _ := F.eval_one }⟩
  let i := ContinuousMap.id (O b)
  exact ((pre_homotopic hp).trans (pre_refl b)).trans
    ((trans_refl i).symm.trans (mul_homotopic (.refl i) hc.symm))

abbrev D (b : X) := O (Path.refl b)

def swap (b : X) : C(D b,D b) where
  toFun p := {
    toFun s := {
      toFun t := p t s
      continuous_toFun := by fun_prop
      source' := congrArg (fun q : O b => q s) p.source
      target' := congrArg (fun q : O b => q s) p.target }
    continuous_toFun := Path.continuous_uncurry_iff.mp
      (show Continuous (fun t : I × I => p t.2 t.1) by fun_prop)
    source' := Path.ext (funext fun t => (p t).source)
    target' := Path.ext (funext fun t => (p t).target) }
  continuous_toFun := Path.continuous_uncurry_iff.mp (Path.continuous_uncurry_iff.mp
    (show Continuous (fun t : (D b × I) × I => t.1.1 t.2 t.1.2) by fun_prop))

def horizontal (p q : C(Y,D b)) : C(Y,D b) :=
  (swap b).comp (mul ((swap b).comp p) ((swap b).comp q))

lemma horizontal_apply (p q : C(Y,D b)) (y : Y) (s : I) :
    horizontal p q y s = (p y s).trans (q y s) := by
  apply Path.ext
  funext t
  change ((swap b (p y)).trans (swap b (q y))) t s = _
  rw [Path.trans_apply,Path.trans_apply]
  split <;> rfl

lemma horizontal_homotopic {p q r s : C(Y,D b)} (f : p.Homotopic r) (g : q.Homotopic s) :
    (horizontal p q).Homotopic (horizontal r s) :=
  let e := ContinuousMap.Homotopic.refl (swap b)
  e.comp (mul_homotopic (e.comp f) (e.comp g))

lemma horizontal_right (p : C(Y,D b)) :
    (horizontal p (ContinuousMap.const _ (Path.refl (Path.refl b)))).Homotopic p :=
  (ContinuousMap.Homotopic.refl (swap b)).comp (trans_refl ((swap b).comp p))

lemma horizontal_left (p : C(Y,D b)) :
    (horizontal (ContinuousMap.const _ (Path.refl (Path.refl b))) p).Homotopic p :=
  (ContinuousMap.Homotopic.refl (swap b)).comp (refl_trans ((swap b).comp p))

lemma interchange (p q r s : C(Y,D b)) :
    mul (horizontal p q) (horizontal r s) = horizontal (mul p r) (mul q s) := by
  apply ContinuousMap.ext
  intro y
  apply Path.ext
  funext t
  rw [horizontal_apply]
  change ((horizontal p q y).trans (horizontal r s y)) t =
    (((p y).trans (r y)) t).trans (((q y).trans (s y)) t)
  rw [Path.trans_apply,Path.trans_apply,Path.trans_apply]
  split <;> rw [horizontal_apply]

lemma eckmann (p q : C(Y,D b)) : (mul p q).Homotopic (mul q p) := by
  refine (mul_homotopic (horizontal_right p).symm (horizontal_left q).symm).trans ?_
  rw [interchange]
  refine (horizontal_homotopic (trans_refl p) (refl_trans q)).trans ?_
  refine (horizontal_homotopic (refl_trans p).symm (trans_refl q).symm).trans ?_
  rw [←interchange]
  exact mul_homotopic (horizontal_left q) (horizontal_right p)

theorem double (b : X) : Central (Path.refl b) :=
  fun p => eckmann (ContinuousMap.const _ p) (ContinuousMap.id _)

end Monodromy.Singular.LoopOps
