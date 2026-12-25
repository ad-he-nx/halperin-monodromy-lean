module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.PathConnected
public import ArbitraryMonodromy.SerreTheorems

@[expose] public section

/-! A connected Hausdorff CW base is path connected. Path components
and their complements are closed by the weak topology on closed cells. -/

noncomputable section
namespace Monodromy.Manuscript
open Topology Set Metric Singular Singular.Fib

variable {B : Type} [TopologicalSpace B] [T2Space B] [CWComplex (univ : Set B)]

lemma saturated_closed (s : Set B) (h : ∀ x ∈ s, ∀ y, Joined x y → y ∈ s) : IsClosed s := by
  apply (CWComplex.closed univ s (subset_univ _)).mpr
  intro n j
  let c := RelCWComplex.closedCell n j
  have hc : IsPathConnected c :=
    ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
      ⟨0,mem_closedBall_self zero_le_one⟩).image' (RelCWComplex.continuousOn n j)
  rcases (s ∩ c).eq_empty_or_nonempty with he|⟨x,hx,hxc⟩
  · rw [he]; exact isClosed_empty
  · have hs : c ⊆ s := fun y hy => h x hx y (hc.joinedIn x hxc y hy).joined
    rw [inter_eq_self_of_subset_right hs]
    exact RelCWComplex.isClosed_closedCell

theorem connected_cw (B : Type) [TopologicalSpace B] [T2Space B] [ConnectedSpace B]
    [CWComplex (univ : Set B)] : PathConnectedSpace B := by
  refine ⟨inferInstance,fun b y => ?_⟩
  let s := {x | Joined b x}
  have hs : IsClosed s := saturated_closed _ (fun _ hx _ p => Joined.trans hx p)
  have hc : IsClosed sᶜ := saturated_closed _ (fun _ hx _ p hy => hx (Joined.trans hy p.symm))
  have eq : s = univ := IsClopen.eq_univ ⟨hs,isClosed_compl_iff.mp hc⟩ ⟨b,Joined.refl b⟩
  exact (eq.symm ▸ (mem_univ y) : y ∈ s)

variable [ConnectedSpace B] {E : Type} [TopologicalSpace E] {π : C(E,B)}
    (h : DiskLifting π) (b : B)

include h in
theorem theorem_one {A : Type} [CommRing A] [Algebra ℚ A] (M : Model ℚ (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) :
    Pages.Collapse (sequence ℚ π).obj := by
  have := connected_cw B
  exact h.theorem_one b M ci even

include h in
theorem theorem_five {k : Type} [Field k] [Finite k] (p : ℕ) [CharP k p] [Fact p.Prime]
    {A : Type} [CommRing A] [Algebra k A] (M : Model k (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) (size : Module.finrank k A < p) :
    Pages.Collapse (sequence k π).obj := by
  have := connected_cw B
  exact h.theorem_five b M p size ci even

end Monodromy.Manuscript
