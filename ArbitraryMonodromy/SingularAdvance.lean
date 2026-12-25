module

public import ArbitraryMonodromy.SingularDiskSerre
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

/-! Advancing a family of lifts in one bundle chart. A time function
on the parameter space records how far each path has been lifted.
The advance takes place on a closed subset of the chart. -/

noncomputable section
namespace Monodromy.Singular.Fib
open Bundle (Trivialization)
open Set
open scoped unitInterval
universe u v w z

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {F : Type u} [TopologicalSpace F] {A : Type z} [TopologicalSpace A]
    {π : C(Y,X)}

/-- Local product coordinates for a projection with an arbitrary total space. -/
structure Atlas (π : C(Y,X)) (F : Type u) [TopologicalSpace F] where
  chart : X → Trivialization F π
  mem : ∀ x, x ∈ (chart x).baseSet

namespace Atlas

def Reached (π : C(Y,X)) (G : C(I × A,X)) (f : C(A,Y)) (p : C(A,I)) : Prop :=
  ∃ g : C(A,Y), (∀ a, π (g a) = G (p a,a)) ∧
    ∀ a, (∀ t, G (t,a) = G (0,a)) → g a = f a

variable {G : C(I × A,X)} {f : C(A,Y)} {p q : C(A,I)} {U K : Set A}

lemma Reached.advance (h : Reached π G f p) (e : Trivialization F π)
    (hu : IsOpen U) (hk : IsClosed K) (sub : K ⊆ U)
    (hp : ∀ a ∈ U, G (p a,a) ∈ e.baseSet)
    (hq : ∀ a ∈ U, G (q a,a) ∈ e.baseSet)
    (same : ∀ a ∉ K, p a = q a) : Reached π G f q := by
  classical
  obtain ⟨g,proj,fixed⟩ := h
  let r : A → Y := fun a => if a ∈ U then e.lift (g a) (G (q a,a)) else g a
  have source (a : A) (ha : a ∈ U) : π (g a) ∈ e.baseSet := by rw [proj]; exact hp a ha
  have agree (a : A) (he : G (p a,a) = G (q a,a)) : r a = g a := by
    unfold r
    by_cases h : a ∈ U
    · rw [ite_eq_left h,← he,← proj]
      exact Trivialization.lift_self (source a h)
    · exact ite_eq_right h
  have inside : ContinuousOn r U := by
    let m : C(U,e.source × e.baseSet) := {
      toFun a := (⟨g a.val,e.mem_source.mpr (source _ a.property)⟩,
        ⟨G (q a.val,a.val),hq _ a.property⟩)
    }
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : U.domRestrict r = fun a => (e.liftCM (m a)).val := by
      funext a
      exact ite_eq_left a.property
    rw [eq]
    exact continuous_subtypeVal.comp (e.liftCM.continuous.comp m.continuous)
  have outside : ContinuousOn r Kᶜ := by
    apply g.continuous.continuousOn.congr
    intro a ha
    exact agree a (by rw [same a ha])
  have cont : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro a
    by_cases ha : a ∈ K
    · exact hu.continuousOn_iff.mp inside (sub ha)
    · exact hk.isOpen_compl.continuousOn_iff.mp outside ha
  refine ⟨⟨r,cont⟩,fun a => ?_,fun a ha => (agree a ((ha _).trans (ha _).symm)).trans
    (fixed a ha)⟩
  change π (r a) = _
  by_cases ha : a ∈ U
  · rw [show r a = e.lift (g a) (G (q a,a)) from ite_eq_left ha]
    exact Trivialization.proj_lift (hq a ha)
  · rw [show r a = g a from ite_eq_right ha,proj,same a (mt (@sub a) ha)]

end Atlas
end Monodromy.Singular.Fib
