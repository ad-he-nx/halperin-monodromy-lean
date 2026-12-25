module

public import ArbitraryMonodromy.SectionSixLift
public import ArbitraryMonodromy.SingularOcticFibre

@[expose] public section

/-! Comparing the model automorphism with the geometric monodromy. -/

noncomputable section
namespace Monodromy.PL.SectionSix
open Singular Singular.Fib Pell Closed
variable {Y : Type} [TopologicalSpace Y] (M : Model ℚ Y Cup) (h : M.grade = Cup.monodromy.grade)

open Singular.Octic Singular.Octic.Forms Singular.MappingTorus

lemma forward_cls {n : ℕ} (p : Poly w n) :
    forward.mapH n (cls twoOdd n p) = cls twoOdd n (transform gen n p) :=
  congrArg (model.toH n) (Subtype.ext (forward_spec.poly n p))

include h in
theorem compatible :
    ∃ b : model.Hom (rationalForms Y), b.QuasiIso ∧
      ∀ n (x : model.H n),
        M.embed n (rational Y n (b.mapH n (forward.mapH n x))) =
          Cup.monodromy.rep gen (M.embed n (rational Y n (b.mapH n x))) := by
  obtain ⟨b,hb,hb'⟩ := model_exists M h
  have lab (i : ℕ) (p : Poly w i) :
      M.embed i (rational Y i (b.mapH i (cls twoOdd i p))) = Cup.evaluate p.val :=
    (Cup.quotientEquiv.symm_apply_eq.mp (hb' i p))
  refine ⟨b,hb,?_⟩
  intro i x
  obtain ⟨p,rfl⟩ := presentation.onto i x
  rw [forward_cls,lab,lab]
  exact Cup.substitute_eval _ _

/-- After comparison with the actual fibre, the strict automorphism
of the model induces transport along the chosen loop in degree two. -/
theorem geometric_monodromy :
    ∃ b : model.Hom (rationalForms Octic.Y), b.QuasiIso ∧
      ∀ x : model.H 2, rational Octic.Y 2 (b.mapH 2 (forward.mapH 2 x)) =
        ((disk pell).serre.condition ℚ).move (loop (-1)) 2 (rational Octic.Y 2 (b.mapH 2 x)) := by
  obtain ⟨b,hb,he⟩ := compatible fibreModel example_pell.2.2.1
  exact ⟨b,hb,fun x => fibreModel.embed_injective _ ((he 2 x).trans (computed_action _).symm)⟩

end Monodromy.PL.SectionSix

