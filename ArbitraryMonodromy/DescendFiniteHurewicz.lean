module

public import ArbitraryMonodromy.DescendHurewiczComponent
public import ArbitraryMonodromy.DescendFiniteTransgression
public import ArbitraryMonodromy.DescendRationalHurewicz

@[expose] public section

/-! Rational Hurewicz through finite lower homotopy groups. We use the
component of the constant map at every loop stage and average over the
other components before applying the transgression. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open LoopOps
open scoped Topology
variable {X : Type} [TopologicalSpace X] (x : X) {m n : ℕ}

def FiniteBelow (x : X) (n : ℕ) : Prop := ∀ i : ℕ, i < n → Finite (π_ (i+1) X x)

lemma FiniteBelow.lower {x : X} (h : FiniteBelow x n) (hm : m ≤ n) : FiniteBelow x m :=
  fun i hi => h i (by omega)

lemma finiteFundamental (h : FiniteBelow x (m+1)) :
    Finite (FundamentalGroup (Component x m) (point x m)) := by
  have := h m (Nat.lt_succ_self m)
  exact Finite.of_injective _ (componentPi x m).symm.injective

lemma finite_first (k : Type) [Field k] [CharZero k] (h : FiniteBelow x (m+1)) :
    Subsingleton (H k (Component x m) 1) := by
  have := h m (Nat.lt_succ_self m)
  have hz : ∀ f : Additive (π_ (m+1) X x) →+ k, f = 0 := by
    intro f
    apply AddMonoidHom.ext
    intro a
    have e := congrArg f (addOrderOf_nsmul_eq_zero a)
    rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul k,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr (addOrderOf_pos a).ne')
  exact ⟨fun a b => (degreeOneComponent x m k).injective ((hz _).trans (hz _).symm)⟩

variable [SimplyConnectedSpace X] {k : Type} [Field k] [CharZero k]

def finiteStageStep (m : ℕ) (h : FiniteBelow x (m+1))
    (van : ∀ i : ℕ, i < n → Subsingleton (H k (Component x (m+1)) (i+1))) :
    H k (Component x (m+1)) (n+1) ≃ₗ[k] H k (Component x m) (n+2) := by
  have := finiteFundamental x h
  let e := homotopyEquiv (ModuleCat.of k k) (componentNext x m).toHomotopyEquiv
  have hv (i : ℕ) (hi : i < n) :
      Subsingleton (H k (K (point x m)) (i+1)) := by
    have := van i hi
    exact (e (i+1)).injective.subsingleton
  exact (e (n+1)).symm.trans (finiteStep (componentCentral x m) hv)

theorem finiteStageVanish (k : Type) [Field k] [CharZero k] (m n : ℕ)
    (h : FiniteBelow x (m+n+1)) : Subsingleton (H k (Component x m) (n+1)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero => exact finite_first x k h
    | succ n =>
      have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Component x (m+1)) (i+1)) :=
        ih i (by omega) (m+1) (h.lower (by omega))
      have := ih n (by omega) (m+1) (h.lower (by omega))
      exact (finiteStageStep x m (h.lower (by omega)) van).symm.injective.subsingleton

def finiteIterate (k : Type) [Field k] [CharZero k] (m n : ℕ) (h : FiniteBelow x (m+n)) :
    H k (Component x m) (n+1) ≃ₗ[k] H k (Component x (m+n)) 1 := by
  induction n generalizing m with
  | zero => exact LinearEquiv.refl _ _
  | succ n ih =>
    have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Component x (m+1)) (i+1)) :=
      finiteStageVanish x k _ _ (h.lower (by omega))
    rw [show m+(n+1) = m+1+n by omega]
    exact (finiteStageStep x m (h.lower (by omega)) van).symm.trans
      (ih (m+1) (h.lower (by omega)))

theorem finite_vanish (k : Type) [Field k] [CharZero k] (n : ℕ) (h : FiniteBelow x (n+1)) :
    Subsingleton (H k X (n+1)) := by
  have := finiteStageVanish x k 0 n (h.lower (by omega))
  exact (homotopyEquiv (ModuleCat.of k k) (componentInitial x).toHomotopyEquiv _).injective.subsingleton

def finite_first_iso (k : Type) [Field k] [CharZero k] (n : ℕ) (h : FiniteBelow x n) :
    H k X (n+1) ≃ₗ[k] (Additive (π_ (n+1) X x) →+ k) := by
  have e := finiteIterate x k 0 n (h.lower (by omega))
  rw [Nat.zero_add] at e
  exact (homotopyEquiv (ModuleCat.of k k) (componentInitial x).toHomotopyEquiv _).trans
    (e.trans (degreeOneComponent x n k))

def finite_rational (n : ℕ) (h : FiniteBelow x (n+1)) :
    H ℚ X (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (finite_first_iso x ℚ (n+1) h).trans (rationalDual x n)

end Monodromy.Singular.Hurewicz
