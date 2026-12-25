module

public import ArbitraryMonodromy.DescendDegeneracy

@[expose] public section

/-! The partial homotopy used in normalization. On cochains already
annihilated by the first j codegeneracies, the commutator of d with
codegeneracy j is a short alternating sum. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L : System k X} {n m : ℕ}


lemma sum_step {V : Type w} [AddCommGroup V] (k : Type u) [Field k]
    [Module k V] (j t : ℕ) (f g : ℕ → V)
    (early : ∀ i < j, g i = 0) (pair : g j = g (j+1))
    (late : ∀ i, j < i → g (i+1) = f i) :
    (∑ i ∈ range (j+1+t), (-1 : k)^i • f i) +
      (∑ i ∈ range (j+2+t), (-1 : k)^i • g i) =
      ∑ i ∈ range (j+1), (-1 : k)^i • f i := by
  have before : ∑ i ∈ range (j+2), (-1 : k)^i • g i = 0 := by
    have hz : ∑ i ∈ range j, (-1 : k)^i • g i = 0 := by
      exact sum_eq_zero fun i hi => by rw [early i (mem_range.mp hi),smul_zero]
    rw [sum_range_succ,sum_range_succ,hz,zero_add,pair,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]
  have after : ∑ i ∈ range t, (-1 : k)^(j+2+i) • g (j+2+i) =
      -∑ i ∈ range t, (-1 : k)^(j+1+i) • f (j+1+i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [show j+2+i = j+1+i+1 by omega,late _ (by omega),pow_succ,mul_neg_one,neg_smul]
  rw [sum_range_add,sum_range_add (f := fun i => (-1 : k)^i • g i),before,zero_add,after,
    add_neg_cancel_right]

variable {S} {j : ℕ} {x : (S.C (n+1)).obj L}

lemma PartialNormal.commutator (h : S.PartialNormal j x) (hj : j ≤ n) :
    S.d n L (S.pull L (repeatAt n j hj) x) +
      S.pull L (repeatAt (n+1) j (by omega)) (S.d (n+1) L x) =
    ∑ i ∈ range (j+1), (-1 : k)^i • S.pull L (omitAt n i) (S.pull L (repeatAt n j hj) x) := by
  rw [S.d_apply,S.d_apply,map_sum]
  simp only [map_smul,S.pull_comp]
  rw [show range (n+2) = range (j+1+(n+1-j)) by congr 1; omega,
    show range (n+1+2) = range (j+2+(n+1-j)) by congr 1; omega]
  apply sum_step
  · intro i hi
    exact h.kill (earlier_repeat j i _ hi) (by omega)
  · rw [(cancel_repeat j (show j ≤ n+1 by omega)).1,
      (cancel_repeat j (show j ≤ n+1 by omega)).2]
  · intro i hi
    rw [commute_repeat j hj i hi]

lemma PartialNormal.correction (h : S.PartialNormal j x) (hj : j ≤ n)
    (hn : S.Normal (S.d (n+1) L x)) :
    S.d n L (S.pull L (repeatAt n j hj) x) =
    ∑ i ∈ range (j+1), (-1 : k)^i • S.pull L (omitAt n i) (S.pull L (repeatAt n j hj) x) := by
  have H := h.commutator hj
  rw [hn (n+1) (by omega),add_zero] at H
  exact H

lemma PartialNormal.at_current (h : S.PartialNormal j x) (hj : j ≤ n)
    (hn : S.Normal (S.d (n+1) L x)) :
    S.pull L (repeatAt n j hj) (S.d n L (S.pull L (repeatAt n j hj) x)) =
      (-1 : k)^j • S.pull L (repeatAt n j hj) x := by
  rw [h.correction hj hn,map_sum,sum_range_succ]
  rw [sum_eq_zero (s := range j),zero_add]
  · rw [map_smul,S.pull_comp,(cancel_repeat j hj).1,S.pull_id]
  · intro i hi
    rw [map_smul,S.pull_comp,S.pull_comp,
      show ((repeatAt n j hj).comp (omitAt n i)).comp (repeatAt n j hj) =
        (repeatAt n j hj).comp ((omitAt n i).comp (repeatAt n j hj)) from rfl,
      h.kill (repeat_before j j i hj hj le_rfl (mem_range.mp hi)) (by have := mem_range.mp hi; omega),
      smul_zero]

end Monodromy.LocalSystems.SimplexData
