module

public import ArbitraryMonodromy.DescendDeckModel
public import ArbitraryMonodromy.RationalTransfer
public import ArbitraryMonodromy.SingularBarOne

@[expose] public section

/-! The input to the loop-space iteration. A path-space comparison
gives a free model with zero differential for the component of the
constant loop. Its first generators give degree-one cohomology. The
higher ones give the generators of the next simply connected model. -/

noncomputable section
namespace Monodromy.PL.Deck
open Bar DGA Singular.LoopOps
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def LoopModels : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X),
    (forms b).SimplyConnected → (∀ i, FiniteDimensional ℚ ((forms b).H i)) →
      ∃ E : Extension (Minimal.limit (forms b)), ∃ f : E.F.Hom (rationalForms (K b)), f.QuasiIso

structure Input [PathConnectedSpace X] (b : X) : Prop where
  conn : (forms b).SimplyConnected
  fin : ∀ i, FiniteDimensional ℚ ((forms b).H i)

structure Step [PathConnectedSpace X] (b : X) (Y : Type) [TopologicalSpace Y] where
  data : Extension (Minimal.limit (forms b))
  arrow : data.F.Hom (rationalForms Y)
  quasi : arrow.QuasiIso

lemma pull_homeo (e : Y ≃ₜ X) : (DGA.pull Cylinder.cone e.toContinuousMap).QuasiIso :=
  RationalEquivalence.pull fun i =>
    (Singular.homotopyEquiv (ModuleCat.of ℚ ℚ) e.toHomotopyEquiv i).bijective

variable [PathConnectedSpace X] {b : X}

def step (h : LoopModels) (a : Input b) (e : Y ≃ₜ K b) : Step b Y := by
  let E := (h b a.conn a.fin).choose
  let f : E.F.Hom (rationalForms (K b)) := (h b a.conn a.fin).choose_spec.choose
  have q : f.QuasiIso := (h b a.conn a.fin).choose_spec.choose_spec
  refine ⟨E,(DGA.pull Cylinder.cone e.toContinuousMap).comp f,fun n => ?_⟩
  rw [Hom.mapH_comp]
  exact (pull_homeo e n).comp (q n)

namespace Step
variable (s : Step b Y)

def cohomology (n : ℕ) : s.data.F.obj n ≃ₗ[ℚ] Singular.H ℚ Y n :=
  read s.data.zero_d s.arrow s.quasi n

def first : (Minimal.limit (forms b)).Q 2 ≃ₗ[ℚ] Singular.H ℚ Y 1 :=
  s.data.first.trans (s.cohomology 1)

include s in
theorem finite (a : Input b) (n : ℕ) : FiniteDimensional ℚ (Singular.H ℚ Y n) := by
  have := s.data.finite (fun i => Minimal.finite_indecomposables _ a.conn a.fin (i+2)) n
  exact (s.cohomology n).finiteDimensional

variable [PathConnectedSpace Y] {y : Y} (hm : Singular.Deck.Mobile y)

include s hm in
theorem next (a : Input b) : Input y := by
  have := s.finite a 1
  refine ⟨connected hm,fun n => ?_⟩
  have := s.finite a n
  exact Deck.finite hm n

def higher (a : Input b) (i : ℕ) :
    (Minimal.limit (forms b)).Q (i+3) ≃ₗ[ℚ] (Minimal.limit (forms y)).Q (i+2) :=
  have := s.finite a 1
  model_higher hm s.data.free s.data.zero_d s.arrow s.quasi i

end Step
end Monodromy.PL.Deck
