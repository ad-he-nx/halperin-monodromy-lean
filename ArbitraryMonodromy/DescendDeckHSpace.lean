module

public import ArbitraryMonodromy.DescendDeckMotion
public import Mathlib.Topology.Homotopy.HSpaces

@[expose] public section

/-! Every loop at the neutral element of an H-space is the track of a
self-homotopy of the identity up to based homotopy. The left unit
homotopy makes the endpoints agree and the right unit homotopy
identifies the resulting track. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LoopOps
open scoped unitInterval HSpaces
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma mobile_space (X : Type) [TopologicalSpace X] [HSpace X] :
    Mobile (HSpace.e : X) := by
  let e : X := HSpace.e
  let f : C(X,X) := HSpace.hmul.comp ((ContinuousMap.const X e).prodMk (ContinuousMap.id X))
  let u : f.Homotopy (ContinuousMap.id X) := HSpace.eHmul.toHomotopy
  have ue (t : I) : u (t,e) = e := HSpace.eHmul.eq_snd t (show e ∈ ({e} : Set X) by rfl)
  let v : (HSpace.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X e))).Homotopy
      (ContinuousMap.id X) := HSpace.hmulE.toHomotopy
  have ve (t : I) : v (t,e) = e := HSpace.hmulE.eq_snd t (show e ∈ ({e} : Set X) by rfl)
  intro p
  let M : f.Homotopy f := {
    toFun t := p t.1 ⋀ t.2
    continuous_toFun := by fun_prop
    map_zero_left x := congrArg (fun y => y ⋀ x) p.source
    map_one_left x := congrArg (fun y => y ⋀ x) p.target }
  let q : O e := {
    toFun t := p t ⋀ e
    continuous_toFun := by fun_prop
    source' := (congrArg (fun y => y ⋀ e) p.source).trans HSpace.hmul_e_e
    target' := (congrArg (fun y => y ⋀ e) p.target).trans HSpace.hmul_e_e }
  have hq : q.Homotopic p := by
    refine ⟨{
      toFun t := v (t.1,p t.2)
      continuous_toFun := by fun_prop
      map_zero_left t := v.map_zero_left _
      map_one_left t := v.map_one_left _
      prop' := ?_ }⟩
    intro t a ha
    rcases ha with rfl | ha
    · exact ((congrArg (fun y => v (t,y)) p.source).trans (ve t)).trans q.source.symm
    · obtain rfl : a = 1 := ha
      exact ((congrArg (fun y => v (t,y)) p.target).trans (ve t)).trans q.target.symm
  let E := u.symm.trans (M.trans u)
  have he : trajectory E e = (Path.refl e).trans (q.trans (Path.refl e)) := by
    apply Path.ext
    funext t
    change (u.symm.trans (M.trans u)) (t,e) = _
    rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
    split
    · rw [ContinuousMap.Homotopy.symm_apply]; exact ue _
    · rw [ContinuousMap.Homotopy.trans_apply,Path.trans_apply]
      split
      · rfl
      · exact ue _
  refine ⟨E,?_⟩
  change (trajectory E e).Homotopic p
  rw [he]
  exact (Path.Homotopic.refl_trans _).trans ((Path.Homotopic.trans_refl _).trans hq)

lemma mobile_loop (b : X) : Mobile (Path.refl b) := mobile_space (Path b b)

lemma mobile_iterated (x : X) (m : ℕ) : Mobile (Hurewicz.point x (m+1)) := by
  apply mobile_component
  apply mobile_congr (Hurewicz.successor x m)
  rw [Hurewicz.successor_point]
  exact mobile_loop _

end Monodromy.Singular.Deck
