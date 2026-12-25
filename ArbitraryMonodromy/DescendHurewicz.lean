module

public import ArbitraryMonodromy.DescendLoopStep

@[expose] public section

/-! The dual of the Hurewicz isomorphism in the first possible positive
degree, with field coefficients. Connectivity is expressed directly as
triviality of the lower homotopy groups of the cubical model. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open scoped Topology
universe u v
variable {X : Type v} [TopologicalSpace X] {k : Type u} [Field k]
    (x : X) {m n : ℕ}

lemma Connected.lower {x : X} (h : Connected x n) (hm : m ≤ n) : Connected x m :=
  fun i hi => h i (by omega)

lemma first_vanish [PathConnectedSpace X] (h : Subsingleton (FundamentalGroup X x)) :
    Subsingleton (H k X 1) := by
  exact (Scalar.degree_one k x).injective.subsingleton

variable [PathConnectedSpace X]

def stageStep (m : ℕ) (h : Connected x (m+1))
    (van : ∀ i : ℕ, i < n → Subsingleton (H k (Stage x (m+1)) (i+1))) :
    H k (Stage x (m+1)) (n+1) ≃ₗ[k] H k (Stage x m) (n+2) := by
  have := stages_simple x m h
  let e := homotopyEquiv (ModuleCat.of k k) (successor x m).toHomotopyEquiv
  have hv (i : ℕ) (hi : i < n) :
      Subsingleton (H k (Path (basepoint x m) (basepoint x m)) (i+1)) := by
    have := van i hi
    exact (e (i+1)).injective.subsingleton
  exact (e (n+1)).symm.trans (loopStep _ hv)

theorem stage_vanish (k : Type u) [Field k] (m n : ℕ) (h : Connected x (m+n+1)) :
    Subsingleton (H k (Stage x m) (n+1)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero =>
      have := stages_simple x m h
      exact first_vanish (basepoint x m) inferInstance
    | succ n =>
      have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Stage x (m+1)) (i+1)) :=
        ih i (by omega) (m+1) (h.lower (by omega))
      have := ih n (by omega) (m+1) (h.lower (by omega))
      exact (stageStep x m (h.lower (by omega)) van).symm.injective.subsingleton

def iterate (k : Type u) [Field k] (m n : ℕ) (h : Connected x (m+n)) :
    H k (Stage x m) (n+1) ≃ₗ[k] H k (Stage x (m+n)) 1 := by
  induction n generalizing m with
  | zero => exact LinearEquiv.refl _ _
  | succ n ih =>
    have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Stage x (m+1)) (i+1)) :=
      stage_vanish x k _ _ (h.lower (by omega))
    rw [show m+(n+1) = m+1+n by omega]
    exact (stageStep x m (h.lower (by omega)) van).symm.trans
      (ih (m+1) (h.lower (by omega)))

theorem vanish (k : Type u) [Field k] (n : ℕ) (h : Connected x (n+1)) :
    Subsingleton (H k X (n+1)) := by
  have := stage_vanish x k 0 n (h.lower (by omega))
  exact (homotopyEquiv (ModuleCat.of k k) (initial x).toHomotopyEquiv (n+1)).injective.subsingleton

/-- Dual Hurewicz in degree n+1 for an n-connected space. -/
def first (k : Type u) [Field k] (n : ℕ) (h : Connected x n) :
    H k X (n+1) ≃ₗ[k] (Additive (π_ (n+1) X x) →+ k) := by
  have := stages x n h
  have e := iterate x k 0 n (h.lower (by omega))
  rw [Nat.zero_add] at e
  exact (homotopyEquiv (ModuleCat.of k k) (initial x).toHomotopyEquiv _).trans
    (e.trans (degreeOne x n k))

omit [PathConnectedSpace X] in
lemma connected_one [SimplyConnectedSpace X] : Connected x 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  exact HomotopyGroup.pi1MulEquivFundamentalGroup.injective.subsingleton

omit [PathConnectedSpace X] in
/-- In particular, rational degree two cohomology is the group of
rational-valued additive functionals on the second homotopy group. -/
def second [SimplyConnectedSpace X] :
    H ℚ X 2 ≃ₗ[ℚ] (Additive (π_ 2 X x) →+ ℚ) :=
  first x ℚ 1 (connected_one x)

end Monodromy.Singular.Hurewicz
