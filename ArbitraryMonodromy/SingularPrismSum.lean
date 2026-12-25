module

public import ArbitraryMonodromy.Cofaces

@[expose] public section

/-! The sign computation of the prism identity. A double sum is cut
along its two central diagonals. The outer terms cancel with the terms
of the other composite and the remaining differences telescope. -/

namespace Monodromy.Singular.Prism
open Finset
variable {V : Type*} [AddCommGroup V]

lemma outer {n : ℕ} (a b : ℕ → ℕ → V)
    (left : ∀ i < n, ∀ j ≤ i, a (i+1) j = - b i j)
    (right : ∀ i < n, ∀ j, i < j → a i (j+1) = - b i j) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+2), a i j) +
      (∑ i ∈ range n, ∑ j ∈ range (n+1), b i j) =
        ∑ i ∈ range (n+1), (a i i + a i (i+1)) := by
  let L := fun i => ∑ j ∈ range i, a i j
  let R := fun i => ∑ j ∈ range (n-i), a i (i+2+j)
  have cut (i : ℕ) (hi : i ∈ range (n+1)) :
      ∑ j ∈ range (n+2), a i j = L i + R i + (a i i + a i (i+1)) := by
    have := mem_range.mp hi
    rw [show n+2 = i+2+(n-i) by omega,sum_range_add,
      sum_range_succ (n := i+1),sum_range_succ (n := i)]
    unfold L R
    abel
  have neg (i : ℕ) (hi : i ∈ range n) :
      ∑ j ∈ range (n+1), b i j = -(L (i+1) + R i) := by
    have h := mem_range.mp hi
    rw [show n+1 = i+1+(n-i) by omega,sum_range_add,neg_add]
    unfold L R
    rw [← sum_neg_distrib,← sum_neg_distrib]
    apply congrArg₂ (·+·)
    · apply sum_congr rfl
      intro j hj
      rw [left i h j (by have := mem_range.mp hj; omega),neg_neg]
    · apply sum_congr rfl
      intro j _
      rw [show i+2+j = i+1+j+1 by omega,right i h _ (by omega),neg_neg]
  have hL : ∑ i ∈ range (n+1), L i = ∑ i ∈ range n, L (i+1) := by
    rw [sum_range_succ',show L 0 = 0 by simp [L],add_zero]
  have hR : ∑ i ∈ range (n+1), R i = ∑ i ∈ range n, R i := by
    rw [sum_range_succ,show R n = 0 by simp [R],add_zero]
  rw [sum_congr rfl cut,sum_congr rfl neg]
  simp only [sum_add_distrib,sum_neg_distrib,hL,hR]
  abel

lemma cancel (k : Type*) [Field k] [Module k V] {n : ℕ} (a b : ℕ → ℕ → V)
    (left : ∀ i < n, ∀ j ≤ i, a (i+1) j = b i j)
    (right : ∀ i < n, ∀ j, i < j → a i (j+1) = b i j)
    (mid : ∀ i < n, a i (i+1) = a (i+1) (i+1)) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+2), (-1:k)^(i+j) • a i j) +
      (∑ i ∈ range n, ∑ j ∈ range (n+1), (-1:k)^(i+j) • b i j) =
        a 0 0 - a n (n+1) := by
  have H := outer (n := n) (fun i j => (-1:k)^(i+j) • a i j)
      (fun i j => (-1:k)^(i+j) • b i j) (by
    intro i hi j hj
    rw [left i hi j hj, show i+1+j = i+j+1 by omega,pow_succ,mul_neg_one,neg_smul]) (by
    intro i hi j hj
    rw [right i hi j hj, ← Nat.add_assoc,pow_succ,mul_neg_one,neg_smul])
  refine H.trans ?_
  have eq (i : ℕ) :
      (-1:k)^(i+i) • a i i + (-1:k)^(i+(i+1)) • a i (i+1) =
        a i i - a i (i+1) := by
    have even : (-1:k)^(i+i) = 1 := by rw [← two_mul,pow_mul,neg_one_sq,one_pow]
    rw [← Nat.add_assoc,pow_succ,even,one_mul,one_smul,neg_one_smul,sub_eq_add_neg]
  simp only [eq]
  rw [sum_sub_distrib,sum_range_succ' (n := n) (f := fun i => a i i),
    sum_range_succ (n := n) (f := fun i => a i (i+1))]
  have e := sum_congr (s₁ := range n) rfl (fun i hi => mid i (mem_range.mp hi))
  rw [e]
  abel

end Monodromy.Singular.Prism
