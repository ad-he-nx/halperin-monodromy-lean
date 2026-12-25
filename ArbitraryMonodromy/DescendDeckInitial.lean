module

public import ArbitraryMonodromy.DescendDeckLoop

@[expose] public section

/-! Initial term in the iteration. For a simply connected space the
labelled singular set on the zeroth loop component is equivalent to
the singular set of the space itself. -/

noncomputable section
namespace Monodromy.PL.Deck
open DGA Singular.Hurewicz
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)

lemma descend_quasi : (descend x).QuasiIso := by
  intro n
  refine Function.bijective_iff_has_inverse.mpr ⟨(forget x).mapH n,fun y => ?_,fun y => ?_⟩
  · have h := Hom.mapH_comp (descend x) (forget x) n
    rw [forget_descend,Hom.mapH_id] at h
    exact DFunLike.congr_fun h.symm y
  · have h := Hom.mapH_comp (forget x) (descend x) n
    rw [descend_forget,Hom.mapH_id] at h
    exact DFunLike.congr_fun h.symm y

lemma mobile_initial : Singular.Deck.Mobile (point x 0) := by
  have := (componentInitial x).toHomotopyEquiv.simplyConnectedSpace
  exact fun p => ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id _),
    SimplyConnectedSpace.paths_homotopic _ p⟩

lemma initialInput (fin : ∀ i, FiniteDimensional ℚ (Singular.H ℚ X i)) :
    Input (point x 0) := by
  have ff (i : ℕ) : FiniteDimensional ℚ (Singular.H ℚ (Component x 0) i) := by
    have := fin i
    exact (Singular.homotopyEquiv (ModuleCat.of ℚ ℚ)
      (componentInitial x).toHomotopyEquiv i).finiteDimensional
  have := ff 1
  refine ⟨connected (mobile_initial x),fun i => ?_⟩
  have := ff i
  exact finite (mobile_initial x) i

def initial_Q (fin : ∀ i, FiniteDimensional ℚ (Singular.H ℚ X i)) (i : ℕ) :
    (minimalForms X).Q i ≃ₗ[ℚ] (Minimal.limit (forms (point x 0))).Q i := by
  apply Classical.choice
  have := (componentInitial x).toHomotopyEquiv.simplyConnectedSpace
  let e := (componentInitial x).symm
  let b := point x 0
  have hc := (initialInput x fin).conn
  let u := (DGA.pull Cylinder.cone e.toContinuousMap).comp
    ((descend b).comp (Minimal.projection (forms b)))
  have qu : u.QuasiIso := by
    intro n
    unfold u
    rw [Hom.mapH_comp,Hom.mapH_comp]
    exact (pull_homeo e n).comp ((descend_quasi b n).comp (Minimal.quasiIso _ hc n))
  obtain ⟨f,hf,_⟩ := lift_to_forms (Minimal.cofibrant _ hc.unit_ne) (minimal_quasiIso X) qu
  exact ⟨(f.equivQ hf (Minimal.limit_reduced _) (Minimal.limit_minimal _)
    (Minimal.limit_reduced _) (Minimal.limit_minimal _)
    (Minimal.gradedFree _ (rational_connected X).unit_ne) i).symm⟩

end Monodromy.PL.Deck
