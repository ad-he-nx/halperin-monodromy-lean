module

public import ArbitraryMonodromy.DescendNormalize
public import ArbitraryMonodromy.SerreSequence

@[expose] public section

/-! The normalization algorithm preserves the Serre filtration. Consequently
a filtered r-cycle may be normalized after changing it by a cochain in
filtration p+r and by the coboundary of a cochain in filtration p. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n m : ℕ} {p q r : ℤ}

lemma normalize_filtered (x : ((data k Y).C (n+1)).obj M)
    (hx : x ∈ filtration π p (n+1) M)
    (hd : (data k Y).Normal (L := M) (n := n+2) ((data k Y).d (n+1) M x)) :
    ∃ z : ((data k Y).C n).obj M, z ∈ filtration π p n M ∧ (data k Y).Normal (L := M) (n := n+1)
      (x - (data k Y).d n M z) := by
  let S := data k Y
  have H (j : ℕ) (le : j ≤ n+1) : ∃ z : ((data k Y).C n).obj M, z ∈ filtration π p n M ∧ S.PartialNormal
      (L := M) (n := n) j (x - S.d n M z) := by
    induction j with
    | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      obtain ⟨z,hz,hn⟩ := ih (by omega)
      have hd' : S.Normal (S.d (n+1) M (x - S.d n M z)) := by
        rw [map_sub,S.dd,sub_zero]
        exact hd
      let f := repeatAt n j (by omega)
      have hm : x - S.d n M z ∈ filtration π p (n+1) M :=
        Submodule.sub_mem _ hx (filt_d π hz)
      refine ⟨z+(-1 : k)^j • S.pull M f (x-S.d n M z),Submodule.add_mem _ hz
        (Submodule.smul_mem _ _ (filt_pull π f hm)),?_⟩
      rw [map_add,← sub_sub]
      exact hn.advance (by omega) hd'
  obtain ⟨z,hz,hn⟩ := H (n+1) le_rfl
  exact ⟨z,hz,hn.complete⟩

lemma normalize_cycle (x : ((data k Y).C (n+1)).obj M)
    (hx : x ∈ filtration π p (n+1) M)
    (h : p ≤ q) (hd : (data k Y).d (n+1) M x ∈ filtration π q (n+2) M) :
    ∃ w : ((data k Y).C (n+1)).obj M, w ∈ filtration π q (n+1) M ∧ ∃ z : ((data k Y).C n).obj M, z ∈ filtration π p n M ∧
      (data k Y).Normal (L := M) (n := n+1) (x - w - (data k Y).d n M z) := by
  obtain ⟨w,hw,hn⟩ := normalize_filtered π ((data k Y).d (n+1) M x) hd
    (by rw [(data k Y).dd]; exact (data k Y).normal_vanish)
  refine ⟨w,hw,normalize_filtered π (x - w) (Submodule.sub_mem _ hx
    (filt_mono π h hw)) ?_⟩
  rw [map_sub]
  exact hn

lemma normal_zero_of_factors {x : (C n).obj M} (h : (data k Y).Normal (L := M) (n := n) x)
    {σ : Simplex Y n} (e : Factors σ m) (hm : m < n) :
    x σ = 0 := by
  obtain ⟨τ,f,rfl⟩ := e
  have he : pull M f x = 0 := h m hm f
  have hv := evaluate_restrict (onDelta f) τ (first n) x
  rw [show restrict M (onDelta f) x = 0 from he,map_zero,evaluate_first] at hv
  exact hv.symm

end Monodromy.Singular
