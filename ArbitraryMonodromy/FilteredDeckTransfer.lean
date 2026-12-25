module

public import ArbitraryMonodromy.FilteredDeckInterval
public import ArbitraryMonodromy.RationalFactor

@[expose] public section

/-! Lifting from a cofibrant DGA through an arbitrary rational model
of a simplicial set. The cylinder makes the two endpoints independent. -/

noncomputable section
namespace Monodromy.PL.Shape
open DGA

variable (A : Shape)

theorem endAt_onto (t : Fin 2) : (A.endAt t).pull.Onto :=
  fun i x => ⟨A.project.pull.map i x,rfl⟩

private def interpolation : A.interval.forms.obj 0 :=
  (Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)).deckOnForms
    A.interval 0 ((Read.read A.interval 0).symm (fun s => if s.1 0 = 0 then 0 else 1))

private lemma interpolation_zero : (A.endAt 0).pull.map 0 (interpolation A) = 0 := by
  let F := Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)
  apply Subtype.ext
  funext p s
  change F.app p 0 (fun _ => if (0 : Fin 2) = 0 then (0 : ℚ) else 1) = 0
  exact (congrArg (F.app p 0) (show (fun _ : Face 0 p =>
    if (0 : Fin 2) = 0 then (0 : ℚ) else 1) = 0 by simp; rfl)).trans (map_zero _)

private lemma interpolation_one : (A.endAt 1).pull.map 0 (interpolation A) = A.forms.unit := by
  let F := Diagram.comparison (Standard.contract ℚ) (DGA.extend Cylinder.cone)
  apply Subtype.ext
  funext p s
  change F.app p 0 (fun _ => if (1 : Fin 2) = 0 then (0 : ℚ) else 1) =
    (DGA.diagram Cylinder.cone).unit p
  have h : (fun _ : Face 0 p => if (1 : Fin 2) = 0 then (0 : ℚ) else 1) =
      (Standard.diagram ℚ).unit p := by simp; rfl
  exact (congrArg (F.app p 0) h).trans (F.valid p).unit

theorem endpoints (i : ℕ) (x : A.forms.obj i) :
    ∃ w, (A.endAt 0).pull.map i w = 0 ∧ (A.endAt 1).pull.map i w = x := by
  refine ⟨A.interval.forms.mul i 0 i rfl
    (A.project.pull.map i x) (interpolation A),?_,?_⟩
  · rw [DGA.Hom.map_mul,interpolation_zero,map_zero]
  · rw [DGA.Hom.map_mul,interpolation_one,DGA.mul_one]
    rfl

theorem lift_to_forms {B C : DGA ℚ} (cof : C.Cofibrant)
    {a : B.Hom A.forms} (ha : a.QuasiIso) {f : C.Hom A.forms} (hf : f.QuasiIso) :
    ∃ g : C.Hom B, g.QuasiIso ∧ ∀ i x, a.mapH i (g.mapH i x) = f.mapH i x :=
  Pullback.lift a (A.endAt 0).pull (A.endAt_quasi_zero) (A.endAt_onto 0)
    cof ha A.endAt_quasi_one A.endpoints A.endAt_same hf

end Monodromy.PL.Shape
