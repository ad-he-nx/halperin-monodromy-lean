module

public import ArbitraryMonodromy.SingularAppend

@[expose] public section

/-! If the transition map is a homotopy equivalence, both bridge
projections have sections and lift homotopies with prescribed ends. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus.Bridge
open ContinuousMap
open scoped unitInterval
universe u
variable {Z A : Type u} [TopologicalSpace Z] [TopologicalSpace A]

section Forward
variable (f : C(Z,Z))

def initial : C(Z,Bridge f) where
  toFun z := ⟨(z,ContinuousMap.const I (f z)),rfl⟩
  continuous_toFun := by fun_prop

lemma initial_p (z : Z) : p f (initial f z) = z := rfl
lemma initial_q (z : Z) : q f (initial f z) = f z := rfl

def stretch : C(I × Bridge f,C(I,Z)) :=
  ContinuousMap.curry ⟨fun x => arc f x.1.2 (x.1.1*x.2),by
    have h : Continuous fun x : (I × Bridge f) × I => x.1.1*x.2 :=
      (show Continuous fun x : (I × Bridge f) × I => x.1.1.val*x.2.val by fun_prop).subtype_mk _
    exact ((arc f).continuous.comp (continuous_snd.comp continuous_fst)).eval h⟩

lemma stretch_source (a : I × Bridge f) : stretch f a 0 = f (p f a.2) := by
  change arc f a.2 (a.1*0) = _
  rw [mul_zero,arc_source]

def contract : Homotopy ((initial f).comp (p f)) (ContinuousMap.id (Bridge f)) where
  toFun x := ⟨(p f x.2,stretch f x),stretch_source f x⟩
  continuous_toFun := by fun_prop
  map_zero_left b := ext f rfl (fun t => by
    change arc f b (0*t) = f (p f b)
    rw [zero_mul,arc_source])
  map_one_left b := ext f rfl (fun t => by
    change arc f b (1*t) = arc f b t
    rw [one_mul])

theorem lift_p {a b : C(A,Bridge f)} (G : Homotopy ((p f).comp a) ((p f).comp b)) :
    ∃ F : Homotopy a b, ∀ x, p f (F x) = G x :=
  (stationary_p f).lift (initial f) (initial_p f) ⟨(contract f).symm⟩ G

def traverse : Homotopy (f.comp (p f)) (q f) where
  toFun x := arc f x.2 x.1
  continuous_toFun := by fun_prop
  map_zero_left b := arc_source f b
  map_one_left b := arc_target f b

end Forward

section Backward
variable (f : HomotopyEquiv Z Z)

def terminalArc : C(Z,C(I,Z)) :=
  ContinuousMap.curry ⟨fun x => f.right_inv.some (x.2,x.1),by fun_prop⟩

def terminal : C(Z,Bridge f.toFun) where
  toFun z := ⟨(f.invFun z,terminalArc f z),f.right_inv.some.apply_zero z⟩
  continuous_toFun := by fun_prop

lemma terminal_p (z : Z) : p f.toFun (terminal f z) = f.invFun z := rfl
lemma terminal_q (z : Z) : q f.toFun (terminal f z) = z := f.right_inv.some.apply_one z

lemma contract_terminal :
    (ContinuousMap.id (Bridge f.toFun)).Homotopic ((terminal f).comp (q f.toFun)) := by
  have hp := (f.left_inv.symm.comp (Homotopic.refl (p f.toFun))).trans
    ((Homotopic.refl f.invFun).comp (show (f.toFun.comp (p f.toFun)).Homotopic (q f.toFun)
      from ⟨traverse f.toFun⟩))
  exact Homotopic.trans ⟨(contract f.toFun).symm⟩
    (((Homotopic.refl (initial f.toFun)).comp hp).trans
      ⟨(contract f.toFun).compContinuousMap ((terminal f).comp (q f.toFun))⟩)

theorem lift_q {a b : C(A,Bridge f.toFun)}
    (G : Homotopy ((q f.toFun).comp a) ((q f.toFun).comp b)) :
    ∃ F : Homotopy a b, ∀ x, q f.toFun (F x) = G x :=
  (stationary_q f.toFun).lift (terminal f) (terminal_q f) (contract_terminal f) G

end Backward

end Monodromy.Singular.MappingTorus.Bridge
