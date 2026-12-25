module

public import ArbitraryMonodromy.RationalDifference
public import ArbitraryMonodromy.RationalFunctional

@[expose] public section

/-! Extending a homotopy. The only possible obstruction is the difference of the Hopf invariants. -/

noncomputable section
namespace Monodromy.PL.Hopf
open DGA DGA.Minimal DGA.Pairing Singular.Sphere
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {m n : ℕ}

abbrev pathAlgebra (n : ℕ) := rationalForms (I × S n)

lemma high (n i : ℕ) (hi : n+2 ≠ i) (hp : 0 < i) :
    Subsingleton ((rationalForms (S n)).H i) := by
  have : Subsingleton (Singular.H ℚ (S n) i) := by
    cases i with
    | zero => omega
    | succ i => exact Singular.Sphere.positive ℚ (n+1) (sphere_dimension n) i (by omega)
  exact (rational (S n) i).injective.subsingleton

abbrev ev (n : ℕ) (t : I) := endpoint (S n) t

variable (f g : AlgebraMap X n) (eq : functional f = functional g)
local notation "C" => rationalForms X
local notation "P" => pathAlgebra n
local notation "A" => rationalForms (S n)

lemma across (H : (minimalForms X).Hom (pathAlgebra n)) :
    functional ((ev n 0).comp H) = functional ((ev n 1).comp H) := by
  apply LinearMap.ext
  intro x
  rw [functional,functional,LinearMap.comp_apply,LinearMap.comp_apply,
    ←hopf_natural _ (low (cylinder (sphere_low n))) _ H _ (ev n 0) (fun _ _ => rfl),
    ←hopf_natural _ (low (cylinder (sphere_low n))) _ H _ (ev n 1) (fun _ _ => rfl)]
  unfold ev
  rw [endpoint_same]

include eq in
lemma extension_exact (b : Up C (ev n 0) f (m+1))
    (end1 : ∀ i x, (ev n 1).map i (b.g.map i ((edge C m).map i x)) =
      g.map i ((inclusion C m).map i x))
    (v : (generators C m).V) :
    ∃ c, (A).d (m+1) c = g.map _ (generator C m v) -
      (ev n 1).map _ (b.g.map _ ((generators C m).generator v)) := by
  by_cases hm : n = m
  · subst m
    have top (i : ℕ) (hi : n+1+3 ≤ i) : Subsingleton ((P).H i) := by
      have := high n i (by omega) (by omega)
      exact (endpoint_quasiIso (S n) 0 i).1.subsingleton
    obtain ⟨H,hH⟩ := extendFrom b.g top
    have h₀ (i : ℕ) (x : (model C (n+1)).obj i) :
        ((ev n 0).comp H).map i ((inclusion C (n+1)).map i x) =
          f.map i ((inclusion C (n+1)).map i x) := by
      change (ev n 0).map _ (H.map _ _) = _
      rw [hH,b.comm]
    have h₁ (i : ℕ) (x : (model C n).obj i) :
        g.map i ((inclusion C n).map i x) =
          ((ev n 1).comp H).map i ((inclusion C n).map i x) := by
      change _ = (ev n 1).map _ (H.map _ _)
      rw [←inclusion_edge,hH,end1,inclusion_edge]
    have hh := invariant_same (rational_connected X).unit_ne (low (sphere_low n))
      ((ev n 0).comp H) f (fun i x => by rw [←inclusion_edge,h₀]) (fun v => h₀ _ _)
    have hv : functional g = functional ((ev n 1).comp H) := by
      rw [←eq,←across]
      unfold functional
      rw [hh]
    have he : hopf (rational_connected X).unit_ne (low (sphere_low n)) g =
        hopf (rational_connected X).unit_ne (low (sphere_low n)) ((ev n 1).comp H) :=
      LinearMap.ext fun x => ((rational _ _).trans (orientation n)).injective
        (LinearMap.congr_fun hv x)
    have h' := invariant_exact (rational_connected X).unit_ne (low (sphere_low n))
      g ((ev n 1).comp H) h₁ he v
    have hf : ((ev n 1).comp H).map _ (generator C n v) =
        (ev n 1).map _ (b.g.map _ ((generators C n).generator v)) :=
      congrArg ((ev n 1).map _) (hH _ ((generators C n).generator v))
    rw [hf] at h'
    exact h'
  · let G := generators C m
    let z := g.map _ (generator C m v) - (ev n 1).map _ (b.g.map _ (G.generator v))
    have hz : (A).d _ z = 0 := by
      unfold z
      rw [map_sub,←g.map_d,generator_d,←Hom.map_d]
      erw [←b.g.map_d]
      change _ - (ev n 1).map _ (b.g.map _ (G.adjoin.d _ (G.generator v))) = _
      erw [G.generator_d]
      exact sub_eq_zero.mpr (end1 _ _).symm
    exact ((A).zero_iff ⟨z,hz⟩).mp ((high n (m+2) (by omega) (by omega)).elim _ _)

end Monodromy.PL.Hopf

