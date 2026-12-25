module

public import ArbitraryMonodromy.ClosedModel
public import ArbitraryMonodromy.OcticFibration

@[expose] public section

/-! A concrete four-generator model for the fibre in the infinite-monodromy example. -/

noncomputable section
namespace Monodromy.PL.SectionSix
open Singular Singular.Fib Pell Closed
variable {Y : Type} [TopologicalSpace Y] (M : Model ℚ Y Cup) (h : M.grade = Cup.monodromy.grade)

def w : Bool → ℕ := fun _ => 2
theorem even (a) : Even (w a) := by change Even 2; exact ⟨1,rfl⟩

def e (h : M.grade = Cup.monodromy.grade) : GradedIso M.grade (piece (weights w) (Ideal.ofList equations)) :=
  ⟨Cup.quotientEquiv.symm,fun d x => by rw [h]; rfl⟩

def xy : Poly w 4 :=
  ⟨rel₁,integral.mpr (Pell.homogeneous rel₁ (by simp [equations]))⟩

def quad : Poly w 4 :=
  ⟨rel₂,integral.mpr (Pell.homogeneous rel₂ (by simp [equations]))⟩

abbrev start := DGA.Hom.id (free even)
abbrev oneOdd := nextMap start (n := 3) xy
abbrev twoOdd := nextMap oneOdd (n := 3) quad
abbrev model := (extension oneOdd (n := 3) quad).adjoin

theorem tower : Tower start equations twoOdd :=
  .cons start (n := 3) xy (by decide)
    (.cons oneOdd (n := 3) quad (by decide) (.nil _))

theorem presentation : Presents twoOdd ideal := by
  have pos : ∀ i, 0 < w i := fun _ => by unfold w; decide
  have a := (Closed.start even).step pos (graded_bot _) (n := 3) xy (by decide)
    regular_tail.1
  have b := a.step pos ((graded_bot _).cut (Closed.homogeneous xy)) (n := 3) quad
    (by decide) regular_tail.2.1
  change Presents twoOdd (cut (cut ⊥ rel₁) rel₂) at b
  simpa [ideal,equations,cut,sup_comm] using b

include h in
theorem model_exists :
    ∃ b : model.Hom (rationalForms Y), b.QuasiIso ∧
      ∀ i (p : Poly w i),
        target M (e M h) i (b.mapH i (cls twoOdd i p)) = Ideal.Quotient.mk ideal p.val := by
  obtain ⟨b,hb,hb'⟩ := tower.quasi presentation (presented M (e M h) even)
  exact ⟨b,hb,fun i p => by rw [hb',target_cls]; rfl⟩

end Monodromy.PL.SectionSix

