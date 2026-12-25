module

public import ArbitraryMonodromy.SingularTorus
public import ArbitraryMonodromy.SingularLifting

@[expose] public section

/-! A mapping torus has the homotopy lifting property with arbitrary
parameter space. Lift the change of the circle coordinate to ℝ starting
from zero, and translate the initial points by that displacement. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open scoped unitInterval
open Fib
universe u v
variable {Z : Type u} [TopologicalSpace Z] (φ : Z ≃ₜ Z)

theorem lifting {A : Type v} [TopologicalSpace A] (f : C(A,Total φ)) (G : C(I × A,Base))
    (hf : ∀ a, proj φ (f a) = G (0,a)) :
    ∃ F : C(I × A,Total φ), (∀ a, F (0,a) = f a) ∧ ∀ t a, proj φ (F (t,a)) = G (t,a) := by
  let g : C(I × A,Base) := ⟨fun p => G p - G (0,p.2),by fun_prop⟩
  let c : C(A,ℝ) := .const _ 0
  have hc (a : A) : g (0,a) = (c a:Base) :=
    (sub_self (G (0,a))).trans (AddCircle.coe_zero _).symm
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let r := cov.liftHomotopy g c hc
  have start (a : A) : r (0,a) = 0 := cov.liftHomotopy_zero g c hc a
  have lift (p) : (r p : Base) = G p - G (0,p.2) :=
    congrFun (cov.liftHomotopy_lifts g c hc) p
  let F : C(I × A,Total φ) := {
    toFun p := translate φ (r p) (f p.2)
    continuous_toFun := (translate_continuous φ).comp
      (r.continuous.prodMk (f.continuous.comp continuous_snd))
  }
  refine ⟨F,fun a => ?_,fun t a => ?_⟩
  · change translate φ (r (0,a)) (f a) = _
    rw [start,translate_zero]
  · change proj φ (translate φ (r (t,a)) (f a)) = _
    rw [proj_translate,lift,hf,sub_add_cancel]

theorem hurewicz : Hurewicz (proj φ) := fun _ _ f G => lifting φ f G

theorem disk : DiskLifting (proj φ) := fun _ f G => lifting φ f G

theorem serre : SerreLifting (proj φ) := (disk φ).serre

end Monodromy.Singular.MappingTorus
