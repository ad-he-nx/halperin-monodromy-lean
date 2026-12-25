module

public import ArbitraryMonodromy.DescendDeckRestriction
public import ArbitraryMonodromy.FilteredMinimalRigidity

@[expose] public section

/-! Identification of the indecomposables of the canonical model
of a labelled singular complex. The comparison can be chosen to
induce the original map on all the higher generators in cohomology. -/

noncomputable section
namespace Monodromy.PL.Deck
open Bar DGA
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X}
    (hm : Singular.Deck.Mobile b) [FiniteDimensional ℚ (Singular.H ℚ X 1)]
    {V : ℕ → ModuleCat.{0} ℚ} {F : DGA ℚ}
    (G : Free V F) (h : ∀ i x, F.d i x = 0)
    (f : F.Hom (rationalForms X)) (q : f.QuasiIso)

lemma higher_minimal : G.higher.MinimalDifferential where
  degree_one := ⟨fun x y => (G.higher_reduced.degreeOne x).trans
    (G.higher_reduced.degreeOne y).symm⟩
  decomposes i _ x := by rw [G.higher_zero_d]; exact Submodule.zero_mem _

omit [PathConnectedSpace X] [FiniteDimensional ℚ (Singular.H ℚ X 1)] in
lemma unit_ne_of_rational (f : F.Hom (rationalForms X)) (x : X) : F.unit ≠ 0 := by
  intro h
  have he := f.map_unit
  rw [h,map_zero] at he
  exact (Shape.singular X).unit_ne (ContinuousMap.const _ x) he.symm

include hm G h f q in
theorem higher_limit :
    ∃ g : G.higher.Hom (Minimal.limit (forms b)), g.QuasiIso ∧
      ∀ n x, (Minimal.projection (forms b)).mapH n (g.mapH n x) =
        (higherMap b G h f).mapH n x :=
  G.higher_free.compare G.higher_zero_d _
    (Minimal.quasiIso (forms b) (connected hm)) _ (higher_quasi G h f q hm)

def modelMap := (higher_limit hm G h f q).choose

theorem modelMap_quasi : (modelMap hm G h f q).QuasiIso :=
  (higher_limit hm G h f q).choose_spec.1

theorem modelMap_bijective (i : ℕ) : Function.Bijective ((modelMap hm G h f q).map i) :=
  (modelMap hm G h f q).rigidity (modelMap_quasi hm G h f q)
    G.higher_reduced (higher_minimal G) (Minimal.limit_reduced _) (Minimal.limit_minimal _)
    (Minimal.gradedFree _ (unit_ne b)) i

theorem modelMap_generator (i : ℕ) (v : V (i+1)) :
    (Minimal.projection (forms b)).mapH (i+2)
      ((modelMap hm G h f q).mapH (i+2)
        (asClass G.higher_zero_d _ (G.higher_free.generator (i+1) v))) =
      (forget b).mapH (i+2) (f.mapH (i+2) (asClass h _ (G.generator (i+1) v))) := by
  rw [modelMap,(higher_limit hm G h f q).choose_spec.2,higherMap,
    Hom.mapH_comp,Hom.mapH_comp,LinearMap.comp_apply,LinearMap.comp_apply,
    asClass_map G.higher_zero_d h,G.include_generator]

def model_higher (i : ℕ) :
    V (i+1) ≃ₗ[ℚ] (Minimal.limit (forms b)).Q (i+2) :=
  (G.higher_Q (unit_ne_of_rational f b) i).trans
    (LinearEquiv.ofBijective ((modelMap hm G h f q).mapQ (i+2))
      ((modelMap hm G h f q).mapQ_bijective (modelMap_bijective hm G h f q) _))

theorem model_higher_apply (i : ℕ) (v : V (i+1)) :
    model_higher hm G h f q i v =
      ((Minimal.limit (forms b)).decomposable (i+2)).mkQ
        ((modelMap hm G h f q).map (i+2) (G.higher_free.generator (i+1) v)) := rfl

end Monodromy.PL.Deck
