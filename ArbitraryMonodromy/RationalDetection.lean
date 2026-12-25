module

public import ArbitraryMonodromy.RationalRealization
public import ArbitraryMonodromy.RationalCharacterization

@[expose] public section

/-! A sphere criterion for the rational ellipticity argument. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.Hurewicz Singular.Fib Module LocalSystems Filter
open DGA DGA.Minimal
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Hopf
variable [SimplyConnectedSpace Y] (y : Y)

theorem detected (i : ℕ) (p : Function.Injective (pairing y i))
    (h : Nontrivial ((minimalForms Y).Q (i+2))) : Nontrivial (rationalGroup y i) := by
  by_contra! hz
  exact not_nontrivial_iff_subsingleton.mpr p.subsingleton h

/-- Only one nonzero geometric functional per occupied degree suffices
for the finiteness argument, even if the dimension in that degree is large. -/
theorem detected_of_one (i : ℕ) (h : geometric y i ≠ ⊥) : Nontrivial (rationalGroup y i) := by
  by_contra! hz
  apply h
  rw [←evaluate_range,LinearMap.range_eq_bot]
  exact LinearMap.ext fun u => by rw [hz.elim u 0,map_zero]; rfl

theorem single_iff (i : ℕ) :
    geometric y i ≠ ⊥ ↔ ∃ f : C(Singular.Sphere.S i,Y), f (Singular.Sphere.pt i) = y ∧
      operation (sphere_low i) f ≠ 0 := by
  constructor
  · intro hn
    by_contra! h
    apply hn
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change functional (pull f) = 0
    apply LinearMap.ext
    intro v
    rw [functional_pull,h f hf,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  · rintro ⟨f,hf,hn⟩ he
    have hm := mem_geometric y f hf
    rw [he,Submodule.mem_bot] at hm
    apply hn
    exact LinearMap.ext fun v => (orientation i).injective
      (by rw [←functional_pull,hm,LinearMap.zero_apply,LinearMap.zero_apply,map_zero])

theorem eventually_realizable (h : CompleteIntersection Y) :
    ∀ᶠ i : ℕ in atTop, Realizable y i := by
  obtain ⟨n,hs⟩ := h.pure.stops
  apply eventually_atTop.mpr
  refine ⟨n,fun i hi => ?_⟩
  have := hs (i+2) (by omega)
  rw [realizable_iff]
  exact Subsingleton.elim _ _

end Hopf

namespace RationallyElliptic
variable [SimplyConnectedSpace Y] {y : Y} (ell : RationallyElliptic y)
include ell

theorem generators_of_pairing (inj : ∀ᶠ i : ℕ in atTop, Function.Injective (Hopf.pairing y i)) :
    FiniteGenerators Y :=
  ell.finite_of_detection (inj.mono (fun i => Hopf.detected y i))

theorem generators_of_spheres
    (has : ∀ᶠ i : ℕ in atTop, Nontrivial ((minimalForms Y).Q (i+2)) →
      ∃ f : C(Singular.Sphere.S i,Y), f (Singular.Sphere.pt i) = y ∧ Hopf.operation (Hopf.sphere_low i) f ≠ 0) :
    FiniteGenerators Y :=
  ell.finite_of_detection (has.mono (fun i hi h =>
    Hopf.detected_of_one y i ((Hopf.single_iff y i).mpr (hi h))))

/-- For elliptic spaces with positive Euler characteristic, eventual
realization on spheres is equivalent to the entire structural conclusion. -/
theorem structure_iff (pos : 0 < Monodromy.Pure.euler (Monodromy.Pure.numbers ℚ Y)) :
    CompleteIntersection Y ↔ ∀ᶠ i : ℕ in atTop, Hopf.Realizable y i := by
  refine ⟨Hopf.eventually_realizable y,fun h => ?_⟩
  exact (positive_iff ell.finite pos).mp
    (ell.generators_of_pairing (h.mono (fun i => Hopf.realizable_injective y i)))

theorem pairing_iff (pos : 0 < Monodromy.Pure.euler (Monodromy.Pure.numbers ℚ Y)) :
    CompleteIntersection Y ↔ ∀ᶠ i : ℕ in atTop, Function.Injective (Hopf.pairing y i) := by
  rw [ell.structure_iff pos]
  have equivalence (i : ℕ) : Hopf.Realizable y i ↔ Function.Injective (Hopf.pairing y i) := by
    have := finite_minimal_Q Y ell.cohomology (i+2)
    exact Hopf.realizable_iff_injective y i
  exact ⟨fun h => h.mono (fun i => (equivalence i).mp),
    fun h => h.mono (fun i => (equivalence i).mpr)⟩

end RationallyElliptic

variable [PathConnectedSpace X] {π : C(Y,X)} (h : DiskLifting π) (b : X)
    [SimplyConnectedSpace (fibre π b)] (y : fibre π b) (ell : RationallyElliptic y)
include h ell

theorem collapse_of_pairing
    (inj : ∀ᶠ i : ℕ in atTop, Function.Injective (Hopf.pairing y i))
    (pos : 0 < Monodromy.Pure.euler (Monodromy.Pure.numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_positive h b (ell.generators_of_pairing inj) ell.finite pos

theorem collapse_of_spheres
    (has : ∀ᶠ i : ℕ in atTop, Nontrivial ((minimalForms (fibre π b)).Q (i+2)) →
      ∃ f : C(Singular.Sphere.S i,fibre π b), f (Singular.Sphere.pt i) = y ∧
        Hopf.operation (Hopf.sphere_low i) f ≠ 0)
    (pos : 0 < Monodromy.Pure.euler (Monodromy.Pure.numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_positive h b (ell.generators_of_spheres has) ell.finite pos

end Monodromy.PL

