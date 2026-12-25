module

public import ArbitraryMonodromy.DescendSphereRank
public import ArbitraryMonodromy.SingularHopfFunctional
public import ArbitraryMonodromy.SingularHopfClosed

@[expose] public section

/-! The geometric comparison pairing on a sphere in its first positive
degree, and a detection criterion for more general spaces. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Hurewicz Singular.Sphere DGA Module
open scoped Topology TensorProduct

attribute [local instance] sphere_simple

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] (x : X) (n : ℕ)

theorem low_injective (h : RationalBelow x n)
    (detect : ∀ a : Singular.H ℚ X (n+2), a ≠ 0 →
      ∃ f : C(S n,X), f (pt n) = x ∧ mapH ℚ f (n+2) a ≠ 0) :
    Function.Injective (pairing x n) := by
  apply (injective_iff x n).mpr
  intro v hv
  let A := minimalForms X
  obtain ⟨z,rfl⟩ := (A.decomposable (n+2)).mkQ_surjective v
  let m : A.MinimalDifferential := Minimal.limit_minimal _
  have van := m.vanish (below_rational x n (minimalH X) h)
  have hz : A.d (n+2) z = 0 := m.closed van (by omega) (by omega) z
  let c : A.Z (n+2) := ⟨z,hz⟩
  have hn : minimalH X _ (A.toH (n+2) c) ≠ 0 := by
    intro e
    have ee : A.toH (n+2) c = 0 := (minimalH X _).map_eq_zero_iff.mp e
    have inj : Function.Injective (A.toH (n+2)) := by
      rw [← LinearMap.ker_eq_bot,A.kernel,m.no_boundaries van (by omega) (by omega)]
    have he := inj (ee.trans (map_zero _).symm)
    exact hv ((congrArg (A.decomposable (n+2)).mkQ (congrArg Subtype.val he)).trans (map_zero _))
  obtain ⟨f,hf,hne⟩ := detect _ hn
  exact ⟨f,hf,ne_of_eq_of_ne (operation_closed (sphere_low n) f c) hne⟩

theorem low_bijective (h : RationalBelow x n) [FiniteDimensional ℚ (rationalGroup x n)]
    (detect : ∀ a : Singular.H ℚ X (n+2), a ≠ 0 →
      ∃ f : C(S n,X), f (pt n) = x ∧ mapH ℚ f (n+2) a ≠ 0) :
    Function.Bijective (pairing x n) := by
  let e := rational_generators x n (Minimal.limit_minimal _) (minimalH X) h
  have := e.symm.finiteDimensional
  have hi := low_injective x n h detect
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.finrank_eq).mp hi⟩

theorem sphere_bijective : Function.Bijective (pairing (pt n) n) := by
  have := (sphere_group n).1
  apply low_bijective _ _ (sphere_below n)
  intro a ha
  exact ⟨ContinuousMap.id _,rfl,by rw [mapH,induce_id,LinearMap.id_apply]; exact ha⟩

def spherePair := LinearEquiv.ofBijective _ (sphere_bijective n)

end Monodromy.PL.Hopf
