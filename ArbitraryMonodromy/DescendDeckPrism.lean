module

public import ArbitraryMonodromy.DescendDeckAction

@[expose] public section

/-! A self-homotopy of the identity lifts to a prism from the identity
to the corresponding deck transformation. Its operator preserves
invariance under every subgroup of deck transformations. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems.SimplexData Fib.RelativeRead LoopOps
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X}
    (hm : Mobile b) (E : Motion X) {n : ℕ} {U : Subgroup (G b)} {x : W b n}

def motionPrism (hm : Mobile b) (E : Motion X) :
    Semi.PrismData (Semi.ident (semi b)) (translation (tag (trajectory E b))) where
  cell s i := (Prism.prism E s.1 i,s.2)
  left s i j hi hj := by
    refine Prod.ext (Prism.left E s.1 hi hj) ?_
    exact congrArg (· * s.2) (prism_turn_more b E s.1 i j)
  right s i j hi hj := by
    refine Prod.ext (Prism.right E s.1 hi hj) ?_
    cases j with
    | zero => omega
    | succ j =>
      exact congrArg (· * s.2) ((turn_last b (Prism.prism E s.1 i) (j+1)).trans
        (turn_last b s.1 j).symm)
  middle s i hi := by
    refine Prod.ext (Prism.middle E s.1 hi) ?_
    exact congrArg (· * s.2) ((turn_last b (Prism.prism E s.1 i) i).trans
      (turn_last b (Prism.prism E s.1 (i+1)) i).symm)
  start s := by
    refine Prod.ext (Prism.start E s.1) ?_
    exact (congrArg (· * s.2) (prism_turn b E s.1)).trans (hm.comm _ _)
  stop s := by
    refine Prod.ext (Prism.stop E s.1) ?_
    exact (congrArg (· * s.2) (turn_last b (Prism.prism E s.1 _) _)).trans (one_mul _)

def K (hm : Mobile b) (E : Motion X) (n : ℕ) (x : W b (n+1)) : W b n :=
  (theory b).K (theory b) (motionPrism hm E) n x

lemma K_apply (x : W b (n+1)) (s : Simplex X n) (g : G b) :
    K hm E n x (s,g) = ∑ i ∈ Finset.range (n+1), (-1:ℚ)^i • x (Prism.prism E s i,g) := rfl

lemma invt_K {x : W b (n+1)} (hx : Invt U x) : Invt U (K hm E n x) := by
  intro g hg
  funext ⟨s,a⟩
  rw [T_apply,K_apply,K_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg ((-1:ℚ)^i • ·) ?_
  exact congrFun (hx g hg) (Prism.prism E s i,a)

lemma K_zero : K hm E n 0 = 0 := (theory b).K_zero (theory b) (motionPrism hm E)

include hm in
theorem delta_boundary (a : G b) (hx : Invt U x) (hd : d b n x = 0) : Bd U (Δ a n x) := by
  obtain ⟨F,rfl⟩ := hm.motion a
  cases n with
  | zero =>
    have h : K hm F 0 (d b 0 x) = Δ (tag (trajectory F b)) 0 x :=
      (theory b).homotopy_zero (theory b) (motionPrism hm F) x
    rw [hd,K_zero] at h
    exact h.symm
  | succ n =>
    have h : K hm F (n+1) (d b (n+1) x) + d b n (K hm F n x) =
        Δ (tag (trajectory F b)) (n+1) x :=
      (theory b).homotopy_next (theory b) (motionPrism hm F) x
    rw [hd,K_zero,zero_add] at h
    exact ⟨_,invt_K hm F hx,h⟩

end Monodromy.Singular.Deck
