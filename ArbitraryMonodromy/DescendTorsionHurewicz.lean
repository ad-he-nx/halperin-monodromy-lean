module

public import ArbitraryMonodromy.DescendMeanTransgression

@[expose] public section

/-! Rational Hurewicz for simply connected spaces with torsion lower
homotopy groups. The proof passes to the component of each constant
loop and transgresses the invariant summands of the path fibrations. -/

noncomputable section
namespace Monodromy.Singular.Hurewicz
open LoopOps
open scoped Topology
variable {X : Type} [TopologicalSpace X] (x : X) {m n : ℕ}

def TorsionBelow (x : X) (n : ℕ) : Prop := ∀ i : ℕ, i < n → ∀ g : π_ (i+1) X x, ∃ d : ℕ, 0 < d ∧ g^d = 1

lemma TorsionBelow.lower {x : X} (h : TorsionBelow x n) (hm : m ≤ n) : TorsionBelow x m :=
  fun i hi => h i (by omega)

lemma central_comm {b : X} (hc : Central b) (g h : FundamentalGroup X b) : g*h = h*g := by
  obtain ⟨F⟩ := hc (rep h)
  let p := rep g
  have e : Joined (LoopOps.pre (rep h) p) (post (rep h) p) :=
    ⟨⟨⟨fun t => F (t,p),by fun_prop⟩,F.map_zero_left p,F.map_one_left p⟩⟩
  have q : tag ((rep h).trans (rep g)) = tag ((rep g).trans (rep h)) := tag_path _ _ e
  rwa [tag_trans,tag_trans,tag_rep,tag_rep] at q

def stageMean (k : Type) [Field k] [CharZero k] [SimplyConnectedSpace X] (h : TorsionBelow x (m+1)) :
    Mean k (FundamentalGroup (Component x m) (point x m)) := by
  refine Mean.make k (central_comm (componentCentral x m)) ?_
  intro g
  obtain ⟨a,rfl⟩ := (componentPi x m).surjective g
  obtain ⟨d,hd,he⟩ := h m (Nat.lt_succ_self m) a
  exact ⟨d,hd,by rw [← map_pow,he,map_one]⟩

lemma torsion_first (k : Type) [Field k] [CharZero k] (h : TorsionBelow x (m+1)) :
    Subsingleton (H k (Component x m) 1) := by
  have hz : ∀ f : Additive (π_ (m+1) X x) →+ k, f = 0 := by
    intro f
    apply AddMonoidHom.ext
    intro a
    obtain ⟨d,hd,he⟩ := h m (Nat.lt_succ_self m) a.toMul
    have e := congrArg f (show d • a = 0 from congrArg Additive.ofMul he)
    rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul k,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  exact ⟨fun a b => (degreeOneComponent x m k).injective ((hz _).trans (hz _).symm)⟩

variable [SimplyConnectedSpace X] {k : Type} [Field k] [CharZero k]

def torsionStageStep (m : ℕ) (h : TorsionBelow x (m+1))
    (van : ∀ i : ℕ, i < n → Subsingleton (H k (Component x (m+1)) (i+1))) :
    H k (Component x (m+1)) (n+1) ≃ₗ[k] H k (Component x m) (n+2) := by
  let e := homotopyEquiv (ModuleCat.of k k) (componentNext x m).toHomotopyEquiv
  have hv (i : ℕ) (hi : i < n) :
      Subsingleton (H k (K (point x m)) (i+1)) := by
    have := van i hi
    exact (e (i+1)).injective.subsingleton
  exact (e (n+1)).symm.trans ((stageMean x k h).step (componentCentral x m) hv)

theorem torsionStageVanish (k : Type) [Field k] [CharZero k] (m n : ℕ)
    (h : TorsionBelow x (m+n+1)) : Subsingleton (H k (Component x m) (n+1)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    cases n with
    | zero => exact torsion_first x k h
    | succ n =>
      have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Component x (m+1)) (i+1)) :=
        ih i (by omega) (m+1) (h.lower (by omega))
      have := ih n (by omega) (m+1) (h.lower (by omega))
      exact (torsionStageStep x m (h.lower (by omega)) van).symm.injective.subsingleton

def torsionIterate (k : Type) [Field k] [CharZero k] (m n : ℕ) (h : TorsionBelow x (m+n)) :
    H k (Component x m) (n+1) ≃ₗ[k] H k (Component x (m+n)) 1 := by
  induction n generalizing m with
  | zero => exact LinearEquiv.refl _ _
  | succ n ih =>
    have van (i : ℕ) (hi : i < n) : Subsingleton (H k (Component x (m+1)) (i+1)) :=
      torsionStageVanish x k _ _ (h.lower (by omega))
    rw [show m+(n+1) = m+1+n by omega]
    exact (torsionStageStep x m (h.lower (by omega)) van).symm.trans
      (ih (m+1) (h.lower (by omega)))

theorem torsion_vanish (k : Type) [Field k] [CharZero k] (n : ℕ) (h : TorsionBelow x (n+1)) :
    Subsingleton (H k X (n+1)) := by
  have := torsionStageVanish x k 0 n (h.lower (by omega))
  exact (homotopyEquiv (ModuleCat.of k k) (componentInitial x).toHomotopyEquiv _).injective.subsingleton

def torsion_first_iso (k : Type) [Field k] [CharZero k] (n : ℕ) (h : TorsionBelow x n) :
    H k X (n+1) ≃ₗ[k] (Additive (π_ (n+1) X x) →+ k) := by
  have e := torsionIterate x k 0 n (h.lower (by omega))
  rw [Nat.zero_add] at e
  exact (homotopyEquiv (ModuleCat.of k k) (componentInitial x).toHomotopyEquiv _).trans
    (e.trans (degreeOneComponent x n k))

def torsion_rational (n : ℕ) (h : TorsionBelow x (n+1)) :
    H ℚ X (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (torsion_first_iso x ℚ (n+1) h).trans (rationalDual x n)

end Monodromy.Singular.Hurewicz
