module

public import ArbitraryMonodromy.DescendPartial

@[expose] public section

/-! Simultaneous normalization of cocycles and primitives. At each step
subtract a coboundary which sets the current codegeneracy to zero and
preserves the vanishing already obtained. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L : System k X} {n m : ℕ}


lemma sum_cancel_pair {V : Type w} [AddCommGroup V] (k : Type u) [Field k]
    [Module k V] (i j : ℕ) (h : i < j) (f : ℕ → V)
    (early : ∀ r < i, f r = 0) (pair : f i = f (i+1))
    (late : ∀ r, i+1 < r → f r = 0) :
    ∑ r ∈ range (j+1), (-1 : k)^r • f r = 0 := by
  rw [show j+1 = i+2+(j-i-1) by omega,sum_range_add,sum_range_succ,sum_range_succ]
  have h₀ : ∑ r ∈ range i, (-1 : k)^r • f r = 0 :=
    sum_eq_zero fun r hr => by rw [early r (mem_range.mp hr),smul_zero]
  have h₁ : ∑ r ∈ range (j-i-1), (-1 : k)^(i+2+r) • f (i+2+r) = 0 :=
    sum_eq_zero fun r _ => by rw [late _ (by omega),smul_zero]
  rw [h₀,h₁,zero_add,add_zero,pair,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]

variable {S} {j : ℕ} {x : (S.C (n+1)).obj L}

lemma PartialNormal.at_earlier (h : S.PartialNormal j x) (hj : j ≤ n)
    (hn : S.Normal (S.d (n+1) L x)) (i : ℕ) (hi : i < j) :
    S.pull L (repeatAt n i (by omega)) (S.d n L (S.pull L (repeatAt n j hj) x)) = 0 := by
  rw [h.correction hj hn,map_sum]
  simp only [map_smul]
  apply sum_cancel_pair k i j hi
  · intro r hr
    rw [S.pull_comp,S.pull_comp]
    exact h.kill (repeat_before i j r (hi.le.trans hj) hj hi.le hr) (by omega)
  · rw [S.pull_comp,S.pull_comp (f := omitAt n (i+1)),
      (cancel_repeat i (hi.le.trans hj)).1,(cancel_repeat i (hi.le.trans hj)).2]
  · intro r hr
    rw [S.pull_comp,S.pull_comp]
    exact h.kill (repeat_after i j r (hi.le.trans hj) hj hi hr) hi

lemma PartialNormal.advance (h : S.PartialNormal j x) (hj : j ≤ n)
    (hn : S.Normal (S.d (n+1) L x)) :
    S.PartialNormal (j+1)
      (x - S.d n L ((-1 : k)^j • S.pull L (repeatAt n j hj) x)) := by
  intro i hi le
  rw [map_sub,map_smul,map_smul]
  by_cases e : i = j
  · subst i
    rw [h.at_current hj hn,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,sub_self]
  · have lt : i < j := by omega
    rw [h i hi lt,h.at_earlier hj hn i lt,smul_zero,sub_zero]

variable (S)

/-- A cochain with normalized coboundary can be changed by a coboundary
to a normalized cochain. This includes every cocycle. -/
theorem normalize (x : (S.C (n+1)).obj L) (hx : S.Normal (S.d (n+1) L x)) :
    ∃ z, S.Normal (x - S.d n L z) := by
  have H (j : ℕ) (le : j ≤ n+1) : ∃ z, S.PartialNormal j (x - S.d n L z) := by
    induction j with
    | zero => exact ⟨0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      have hd : S.Normal (S.d (n+1) L (x - S.d n L z)) := by
        rw [map_sub,S.dd,sub_zero]
        exact hx
      refine ⟨z+(-1 : k)^j • S.pull L (repeatAt n j (by omega)) (x - S.d n L z),?_⟩
      rw [map_add,← sub_sub]
      exact hz.advance (by omega) hd
  obtain ⟨z,hz⟩ := H (n+1) le_rfl
  exact ⟨z,hz.complete⟩

/-- Every cohomology class has a normalized cocycle representative. -/
theorem normal_representative (x : S.cochains.cycles n L) :
    ∃ y : S.cochains.cycles n L, S.Normal y.val ∧
      S.cochains.toH n L y = S.cochains.toH n L x := by
  cases n with
  | zero => exact ⟨x,S.normal_zero _,rfl⟩
  | succ n =>
    have hx : S.d (n+1) L x.val = 0 := x.property
    obtain ⟨z,hz⟩ := S.normalize (n := n) (L := L) x.val (by rw [hx]; exact S.normal_vanish)
    let w := S.cochains.incoming n L z
    have hw : S.cochains.toH (n+1) L w = 0 := (S.cochains.zero_iff w).mpr ⟨z,rfl⟩
    exact ⟨x-w,hz,by rw [map_sub,hw,sub_zero]⟩

/-- Every normalized coboundary has a normalized primitive. -/
theorem normal_primitive (x : (S.C n).obj L) (h : S.Normal (S.d n L x)) :
    ∃ y : (S.C n).obj L, S.Normal y ∧ S.d n L y = S.d n L x := by
  cases n with
  | zero => exact ⟨x,S.normal_zero x,rfl⟩
  | succ n =>
    obtain ⟨z,hz⟩ := S.normalize x h
    exact ⟨x-S.d n L z,hz,by rw [map_sub,S.dd,sub_zero]⟩

end Monodromy.LocalSystems.SimplexData
