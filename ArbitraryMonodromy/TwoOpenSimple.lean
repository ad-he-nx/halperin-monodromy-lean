module

public import ArbitraryMonodromy.TwoOpenPaths

@[expose] public section

/-! A simply connected union criterion and the simple connectivity of a suspension. -/

noncomputable section
namespace Monodromy.Singular
namespace TwoOpen
open CategoryTheory Topology
open scoped unitInterval
universe v
variable {X : Type v} [TopologicalSpace X] {U V : Set X} {o x y z : X}

lemma pathClass [SimplyConnectedSpace U] (p q : Path x y)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : arr p = arr q := by
  let a : U := ⟨x,by simpa using hp 0⟩
  let b : U := ⟨y,by simpa using hp 1⟩
  let f : Path a b := {
    toFun t := ⟨p t,hp t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target
  }
  let g : Path a b := {
    toFun t := ⟨q t,hq t⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target
  }
  exact Quotient.sound ((SimplyConnectedSpace.paths_homotopic f g).map
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(U,X)))

lemma piece [SimplyConnectedSpace U]
    (s : ∀ a : X, Hom o a) (hs : ∀ a ∈ U, ∃ p : Path o a, (∀ t, p t ∈ U) ∧ s a = arr p) :
    On s U := by
  intro a b p hp
  obtain ⟨f,hf,ha⟩ := hs a (by simpa using hp 0)
  obtain ⟨g,hg,hb⟩ := hs b (by simpa using hp 1)
  rw [ha,hb,← comp]
  apply pathClass (U := U) _ _ _ hg
  intro t
  have hh : (f.trans p) t ∈ Set.range f ∪ Set.range p := by
    rw [← Path.trans_range]
    exact ⟨t,rfl⟩
  rcases hh with ⟨t,ht⟩|⟨t,ht⟩
  · rw [← ht]; exact hf t
  · rw [← ht]; exact hp t

lemma pieces [PathConnectedSpace X] [SimplyConnectedSpace U] [SimplyConnectedSpace V]
    (ou : IsOpen U) (ov : IsOpen V) (cov : U ∪ V = Set.univ) (hi : IsPathConnected (U ∩ V)) :
    SimplyConnectedSpace X := by
  classical
  obtain ⟨a,ha⟩ := hi.nonempty
  have hu : IsPathConnected U := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hv : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hx (x : X) (h : x ∉ U) : x ∈ V :=
    (show x ∈ U ∪ V by rw [cov]; trivial).resolve_left h
  let s : ∀ x : X, Hom a x := fun x =>
    if h : x ∈ U then arr (hu.joinedIn a ha.1 x h).somePath
    else arr (hv.joinedIn a ha.2 x (hx x h)).somePath
  apply simple s _ _ ou ov cov
  · apply piece
    intro x h
    exact ⟨_,(hu.joinedIn a ha.1 x h).somePath_mem,dite_eq_left h⟩
  · apply piece
    intro x h
    by_cases h' : x ∈ U
    · let j := hi.joinedIn a ha x ⟨h',h⟩
      refine ⟨j.somePath,fun t => (j.somePath_mem t).2,?_⟩
      unfold s
      rw [dite_eq_left h']
      exact pathClass _ _ (hu.joinedIn a ha.1 x h').somePath_mem
        (fun t => (j.somePath_mem t).1)
    · exact ⟨_,(hv.joinedIn a ha.2 x h).somePath_mem,dite_eq_right h'⟩

lemma retract {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace X := by
  obtain ⟨H⟩ := e.left_inv
  refine ⟨Nonempty.map e.invFun inferInstance,fun a b => ?_⟩
  exact (Joined.symm ⟨H.evalAt a⟩).trans
    ((Joined.map (PathConnectedSpace.joined (e a) (e b)) e.invFun.continuous).trans ⟨H.evalAt b⟩)

open Suspension in
theorem suspension {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] :
    SimplyConnectedSpace (Space Y) := by
  have := coneU (X := Y)
  have := coneV (X := Y)
  have := connected (X := Y)
  exact pieces openU openV cover (isPathConnected_iff_pathConnectedSpace.mpr (retract equator))

end TwoOpen

end Monodromy.Singular
