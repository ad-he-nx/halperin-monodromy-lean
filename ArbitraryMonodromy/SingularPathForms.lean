module

public import ArbitraryMonodromy.RationalNatural
public import ArbitraryMonodromy.FilteredGeneratorLift

@[expose] public section

/-! Rational forms on the topological cylinder. Restriction to either
end is a surjective quasi-isomorphism, and arbitrary forms can be
specified independently on the two ends. -/

noncomputable section
namespace Monodromy.PL
open Singular
open scoped unitInterval

theorem pull_quasiIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : (DGA.pull Cylinder.cone e.toFun).QuasiIso := by
  intro i
  let u := homotopyEquiv (ModuleCat.of ℚ ℚ) e i
  have h (x : (rationalForms Y).H i) :
      rational X i ((DGA.pull Cylinder.cone e.toFun).mapH i x) = u (rational Y i x) :=
    rational_natural e.toFun x
  constructor
  · intro x y he
    exact (rational Y i).injective (u.injective
      ((h x).symm.trans ((congrArg (rational X i) he).trans (h y))))
  · intro y
    obtain ⟨z,hz⟩ := u.surjective (rational X i y)
    obtain ⟨x,rfl⟩ := (rational Y i).surjective z
    exact ⟨x,(rational X i).injective ((h x).trans hz)⟩

variable (X : Type) [TopologicalSpace X]

def endpoint (t : I) : (rationalForms (I × X)).Hom (rationalForms X) :=
  DGA.pull Cylinder.cone (⟨fun x => (t,x),by fun_prop⟩ : C(X,I × X))

def extendConstant : (rationalForms X).Hom (rationalForms (I × X)) :=
  DGA.pull Cylinder.cone (⟨Prod.snd,continuous_snd⟩ : C(I × X,X))

lemma endpoint_extendConstant (t : I) (i : ℕ) (x : (rationalForms X).obj i) :
    (endpoint X t).map i ((extendConstant X).map i x) = x := rfl

theorem endpoint_onto (t : I) : (endpoint X t).Onto :=
  fun i x => ⟨(extendConstant X).map i x,endpoint_extendConstant X t i x⟩

def endpointEquiv (t : I) : ContinuousMap.HomotopyEquiv X (I × X) where
  toFun := ⟨fun x => (t,x),by fun_prop⟩
  invFun := ⟨Prod.snd,continuous_snd⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := by
    let m : C(I × X,I × X) := ⟨fun z => (0,z.2),by fun_prop⟩
    refine ContinuousMap.Homotopic.trans (g := m) ⟨?_⟩ ⟨?_⟩
    · exact {
        toFun := fun z => (unitInterval.symm z.1 * t,z.2.2)
        continuous_toFun := by
          apply Continuous.prodMk
          · apply Continuous.subtype_mk; fun_prop
          · exact continuous_snd.comp continuous_snd
        map_zero_left := fun _ => Prod.ext (by simp) rfl
        map_one_left := fun _ => Prod.ext (by simp [m]) rfl }
    · exact {
        toFun := fun z => (z.1 * z.2.1,z.2.2)
        continuous_toFun := by
          apply Continuous.prodMk
          · apply Continuous.subtype_mk; fun_prop
          · exact continuous_snd.comp continuous_snd
        map_zero_left := fun _ => Prod.ext (by simp [m]) rfl
        map_one_left := fun _ => Prod.ext (by simp) rfl }

theorem endpoint_quasiIso (t : I) : (endpoint X t).QuasiIso :=
  pull_quasiIso (endpointEquiv X t)

theorem endpoint_same (i : ℕ) :
    (endpoint X 0).mapH i = (endpoint X 1).mapH i := by
  let f (t : I) : C(X,I × X) := ⟨fun x => (t,x),by fun_prop⟩
  have H : (f 0).Homotopic (f 1) :=
    ⟨⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩⟩
  apply LinearMap.ext
  intro x
  apply (rational X i).injective
  exact (rational_natural (f 0) x).trans
    ((LinearMap.congr_fun (induce_homotopic (ModuleCat.of ℚ ℚ) H i) _).trans
      (rational_natural (f 1) x).symm)

private def step : Scalar.co ℚ (I × X) 0 :=
  fun s => if (s (first 0)).1 = 0 then 0 else 1

private def interpolation : (rationalForms (I × X)).obj 0 :=
  (Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)).onForms
    (I × X) 0 ((Standard.read (I × X) 0).symm (step X))

private lemma interpolation_zero : (endpoint X 0).map 0 (interpolation X) = 0 := by
  let F := Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)
  apply Subtype.ext
  funext p s
  change F.app p 0 (fun _ => if (0 : I) = 0 then (0 : ℚ) else 1) = 0
  exact (congrArg (F.app p 0) (show (fun _ : Face 0 p =>
    if (0 : I) = 0 then (0 : ℚ) else 1) = 0 by simp; rfl)).trans (map_zero _)

private lemma interpolation_one :
    (endpoint X 1).map 0 (interpolation X) = (rationalForms X).unit := by
  let F := Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)
  apply Subtype.ext
  funext p s
  change F.app p 0 (fun _ => if (1 : I) = 0 then (0 : ℚ) else 1) =
    (DGA.diagram Cylinder.cone).unit p
  have h : (fun _ : Face 0 p => if (1 : I) = 0 then (0 : ℚ) else 1) =
      (Standard.diagram ℚ).unit p := by simp; rfl
  exact (congrArg (F.app p 0) h).trans (F.valid p).unit

theorem endpoints (i : ℕ) (x : (rationalForms X).obj i) :
    ∃ w, (endpoint X 0).map i w = 0 ∧ (endpoint X 1).map i w = x := by
  refine ⟨(rationalForms (I × X)).mul i 0 i rfl
    ((extendConstant X).map i x) (interpolation X),?_,?_⟩
  · rw [DGA.Hom.map_mul,interpolation_zero,map_zero]
  · rw [DGA.Hom.map_mul,interpolation_one,DGA.mul_one,endpoint_extendConstant]

theorem endpoints_pair (i : ℕ) (x y : (rationalForms X).obj i) :
    ∃ w, (endpoint X 0).map i w = x ∧ (endpoint X 1).map i w = y := by
  obtain ⟨w,h₀,h₁⟩ := endpoints X i (y-x)
  exact ⟨w + (extendConstant X).map i x,by rw [map_add,h₀,zero_add,endpoint_extendConstant],
    by rw [map_add,h₁,endpoint_extendConstant,sub_add_cancel]⟩

end Monodromy.PL
