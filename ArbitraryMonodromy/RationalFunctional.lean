module

public import ArbitraryMonodromy.RationalSphereMap
public import ArbitraryMonodromy.SingularHopfForms

@[expose] public section

/-! Algebraic sphere maps and the span of actual geometric sphere maps. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Sphere DGA.Pairing Module
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ}

abbrev AlgebraMap (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (minimalForms X).Hom (rationalForms (S n))

def functional (f : AlgebraMap X n) : Dual ℚ ((minimalForms X).Q (n+2)) :=
  ((rational (S n) (n+2)).trans (orientation n)).toLinearMap.comp
    (hopf (rational_connected X).unit_ne (low (sphere_low n)) f)

/-- Every potential rational value on the generators is realized by a
morphism of commutative differential algebras into forms on the sphere. -/
theorem algebraic_onto (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (n : ℕ) :
    Function.Surjective (functional (X := X) (n := n)) := by
  intro φ
  have hi (i : ℕ) (h : n+2 < i) : Subsingleton ((rationalForms (S n)).H i) := by
    have : Subsingleton (Singular.H ℚ (S n) i) := by
      cases i with
      | zero => omega
      | succ i => exact Sphere.positive ℚ (n+1) (sphere_dimension n) i (by omega)
    exact (rational (S n) i).injective.subsingleton
  let e := (rational (S n) (n+2)).trans (orientation n)
  obtain ⟨f,hf⟩ := prescribe (rational_connected X).unit_ne (low (sphere_low n)) hi
    (e.symm.toLinearMap.comp φ)
  refine ⟨f,LinearMap.ext fun v => ?_⟩
  rw [functional,LinearMap.comp_apply,hf,LinearMap.comp_apply]
  exact e.apply_symm_apply _

theorem functional_pull (f : C(S n,X)) (v : (minimalForms X).Q (n+2)) :
    functional (pull f) v = orientation n (operation (sphere_low n) f v) := rfl

/-- Linear span of the functionals coming from actual based maps. -/
def geometric (x : X) (n : ℕ) : Submodule ℚ (Dual ℚ ((minimalForms X).Q (n+2))) :=
  Submodule.span ℚ {φ | ∃ f : C(S n,X), f (pt n) = x ∧ functional (pull f) = φ}

lemma mem_geometric (x : X) (f : C(S n,X)) (h : f (pt n) = x) :
    functional (pull f) ∈ geometric x n :=
  Submodule.subset_span ⟨f,h,rfl⟩

lemma geometric_top (x : X) (n : ℕ) :
    geometric x n = ⊤ ↔ ∀ f : AlgebraMap X n, functional f ∈ geometric x n := by
  constructor
  · intro h f
    rw [h]
    exact Submodule.mem_top
  · intro h
    apply top_unique
    intro φ _
    obtain ⟨f,rfl⟩ := algebraic_onto X n φ
    exact h f

theorem geometric_annihilator (x : X) (v : (minimalForms X).Q (n+2)) :
    v ∈ (geometric x n).dualCoannihilator ↔
      ∀ f : C(S n,X), f (pt n) = x → operation (sphere_low n) f v = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  constructor
  · intro h f hf
    apply (orientation n).injective
    rw [map_zero,←functional_pull]
    exact h _ (mem_geometric x f hf)
  · intro h φ hφ
    have le : geometric x n ≤ LinearMap.ker (Dual.eval ℚ _ v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,hf,rfl⟩
      change functional (pull f) v = 0
      rw [functional_pull,h f hf,map_zero]
    exact le hφ

end Monodromy.PL.Hopf

