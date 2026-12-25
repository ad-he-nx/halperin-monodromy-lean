module

public import ArbitraryMonodromy.SectionSixEquations
public import ArbitraryMonodromy.ClosedLifts

@[expose] public section

/-! The matrix acts by a strict automorphism of the four-generator model. -/

noncomputable section
namespace Monodromy.PL.SectionSix
open Singular Singular.Fib Pell Closed
variable {Y : Type} [TopologicalSpace Y] (M : Model ℚ Y Cup) (h : M.grade = Cup.monodromy.grade)

open DGA.Hirsch
variable (g : Z) (a b c d : ℚ)

structure Lift (g : Z) (a b c d : ℚ) (f : model.Hom model) : Prop where
  poly (n : ℕ) (p : Poly w n) : f.map n (twoOdd.map n p) = twoOdd.map n (transform g n p)
  left : f.map 3 u = a • u + b • v
  right : f.map 3 v = c • u + d • v

theorem construct
    (h : transform g 4 xy = a • xy + b • quad)
    (k : transform g 4 quad = c • xy + d • quad) :
    ∃ f : model.Hom model, Lift g a b c d f := by
  let base := twoOdd.comp (substitute g)
  have he : model.d 3 (a • u + b • v) = base.map 4 first.val := by
    change _ = twoOdd.map 4 (transform g 4 xy)
    erw [map_add,map_smul,map_smul,du,dv,h,map_add,map_smul,map_smul]
  let j := Closed.extend (n := 3) first base _ he
  have he' : model.d 3 (c • u + d • v) = j.map 4 second.val := by
    change _ = twoOdd.map 4 (transform g 4 quad)
    erw [map_add,map_smul,map_smul,du,dv,k,map_add,map_smul,map_smul]
  exact ⟨Closed.extend (n := 3) second j _ he',fun _ _ => rfl,
    extend_ε _ base _ he,extend_ε _ j _ he'⟩

def forward : model.Hom model := (construct _ _ _ _ _ first_transform second_transform).choose
def inverse : model.Hom model := (construct _ _ _ _ _ first_inverse second_inverse).choose

theorem forward_spec : Lift gen 17 6 48 17 forward :=
  (construct _ _ _ _ _ first_transform second_transform).choose_spec
theorem inverse_spec : Lift gen⁻¹ 17 (-6) (-48) 17 inverse :=
  (construct _ _ _ _ _ first_inverse second_inverse).choose_spec

lemma determined (f : model.Hom model)
    (hp : ∀ i (p : Poly w i), f.map i (twoOdd.map i p) = twoOdd.map i p)
    (hu : f.map 3 u = u) (hv : f.map 3 v = v) :
    ∀ i x, f.map i x = x :=
  Closed.agree (n := 3) second f (DGA.Hom.id model)
    (Closed.agree (n := 3) first (f.comp (ι (n := 3) second)) (ι (n := 3) second) hp hu) hv

lemma inverse_forward : ∀ i x, inverse.map i (forward.map i x) = x := by
  apply determined (inverse.comp forward)
  · intro i p
    change inverse.map i (forward.map i _) = _
    rw [forward_spec.poly,inverse_spec.poly]
    have hh := transform_inv gen⁻¹ p
    rw [inv_inv] at hh
    exact congrArg (twoOdd.map i) hh
  · change inverse.map 3 (forward.map 3 u) = _
    rw [forward_spec.left,map_add,map_smul,map_smul,inverse_spec.left,inverse_spec.right]
    module
  · change inverse.map 3 (forward.map 3 v) = _
    rw [forward_spec.right,map_add,map_smul,map_smul,inverse_spec.left,inverse_spec.right]
    module

lemma forward_inverse : ∀ i x, forward.map i (inverse.map i x) = x := by
  apply determined (forward.comp inverse)
  · intro i p
    change forward.map i (inverse.map i _) = _
    rw [inverse_spec.poly,forward_spec.poly,transform_inv]
  · change forward.map 3 (inverse.map 3 u) = _
    rw [inverse_spec.left,map_add,map_smul,map_smul,forward_spec.left,forward_spec.right]
    module
  · change forward.map 3 (inverse.map 3 v) = _
    rw [inverse_spec.right,map_add,map_smul,map_smul,forward_spec.left,forward_spec.right]
    module

theorem automorphism (i : ℕ) : Function.Bijective (forward.map i) :=
  ⟨Function.LeftInverse.injective (inverse_forward i),Function.RightInverse.surjective (forward_inverse i)⟩

end Monodromy.PL.SectionSix

