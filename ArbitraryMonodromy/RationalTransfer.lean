module

public import ArbitraryMonodromy.RationalLift
public import ArbitraryMonodromy.RationalFactor
public import ArbitraryMonodromy.SingularPathForms
public import ArbitraryMonodromy.RationalCriterion

@[expose] public section

/-! Realizing cohomology equivalences of spaces on their minimal algebras. -/

noncomputable section
namespace Monodromy.PL
open DGA Singular
variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

abbrev RationalEquivalence (f : C(X,Y)) : Prop :=
  ∀ i, Function.Bijective (mapH ℚ f i)

theorem RationalEquivalence.pull {f : C(X,Y)} (h : RationalEquivalence f) :
    (DGA.pull Cylinder.cone f).QuasiIso := by
  intro i
  constructor
  · intro x y he
    apply (rational Y i).injective
    apply (h i).1
    rw [←rational_natural,←rational_natural,he]
  · intro y
    obtain ⟨z,hz⟩ := (h i).2 (rational X i y)
    obtain ⟨x,rfl⟩ := (rational Y i).surjective z
    exact ⟨x,(rational X i).injective ((rational_natural f x).trans hz)⟩

theorem lift_to_forms {A C : DGA ℚ} (cof : C.Cofibrant)
    {a : A.Hom (rationalForms X)} (ha : a.QuasiIso)
    {f : C.Hom (rationalForms X)} (hf : f.QuasiIso) :
    ∃ g : C.Hom A, g.QuasiIso ∧ ∀ i x, a.mapH i (g.mapH i x) = f.mapH i x :=
  Pullback.lift a (endpoint X 0) (endpoint_quasiIso X 0) (endpoint_onto X 0)
    cof ha (endpoint_quasiIso X 1) (endpoints X) (endpoint_same X) hf

variable [SimplyConnectedSpace X] [SimplyConnectedSpace Y]

theorem minimal_cofibrant (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    (minimalForms X).Cofibrant :=
  Minimal.cofibrant _ (rational_connected X).unit_ne

/-- A map of minimal algebras implementing the specified cohomology isomorphism. -/
structure Realizes (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    (m : ∀ i : ℕ, H ℚ X i →ₗ[ℚ] H ℚ Y i) where
  hom : (minimalForms X).Hom (minimalForms Y)
  bijective : ∀ i, Function.Bijective (hom.map i)
  acts : ∀ i x, minimalH Y i (hom.mapH i x) = m i (minimalH X i x)

theorem realize {m : ∀ i : ℕ, H ℚ X i →ₗ[ℚ] H ℚ Y i}
    {f : (minimalForms X).Hom (rationalForms Y)} (hf : f.QuasiIso)
    (acts : ∀ i x, rational Y i (f.mapH i x) = m i (minimalH X i x)) :
    Nonempty (Realizes X Y m) := by
  obtain ⟨g,hg,h⟩ := lift_to_forms (minimal_cofibrant X) (minimal_quasiIso Y) hf
  have b := g.rigidity hg (Minimal.limit_reduced _) (Minimal.limit_minimal _)
    (Minimal.limit_reduced _) (Minimal.limit_minimal _)
    (Minimal.gradedFree _ (rational_connected Y).unit_ne)
  exact ⟨g,b,fun i x => (congrArg (rational Y i) (h i x)).trans (acts i x)⟩

theorem RationalEquivalence.realizes {f : C(Y,X)} (h : RationalEquivalence f) :
    Nonempty (Realizes X Y (mapH ℚ f)) := by
  apply realize (f := (DGA.pull Cylinder.cone f).comp (Minimal.projection (rationalForms X)))
  · intro i
    rw [Hom.mapH_comp]
    exact (h.pull i).comp (minimal_quasiIso X i)
  · intro i x
    rw [Hom.mapH_comp,LinearMap.comp_apply]
    exact rational_natural f _

/-- Two restrictions from a common space. The common space does not
need to be simply connected. -/
theorem realize_span {f : C(X,T)} {g : C(Y,T)}
    (hf : RationalEquivalence f) (hg : RationalEquivalence g)
    {m : ∀ i : ℕ, H ℚ X i →ₗ[ℚ] H ℚ Y i}
    (hm : ∀ i x, m i (mapH ℚ f i x) = mapH ℚ g i x) :
    Nonempty (Realizes X Y m) := by
  obtain ⟨u,hu,he⟩ := lift_to_forms (minimal_cofibrant X) hf.pull (minimal_quasiIso X)
  apply realize (f := (DGA.pull Cylinder.cone g).comp u)
  · intro i
    rw [Hom.mapH_comp]
    exact (hg.pull i).comp (hu i)
  · intro i x
    rw [Hom.mapH_comp,LinearMap.comp_apply,rational_natural,←hm,←rational_natural,he]
    rfl

end Monodromy.PL

