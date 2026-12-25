module

public import ArbitraryMonodromy.FilteredEulerLength

@[expose] public section

/-! Elementary cancellations for the Euler characteristic in the two
gradings of a pure polynomial–exterior complex. -/

namespace Monodromy.Pure
open Finset

def alternating (N : ℕ) (f : ℤ → ℕ) : ℤ :=
  ∑ i ∈ range (N+1), (-1:ℤ)^i * (f i : ℤ)

lemma alternating_shift (N : ℕ) (g : ℤ → ℕ) (hg : g (-1) = 0) :
    alternating N (fun i => g (i-1)) =
      -(∑ i ∈ range N, (-1:ℤ)^i * (g i : ℤ)) := by
  rw [alternating,sum_range_succ']
  simp [hg,pow_succ,sum_neg_distrib]

lemma alternating_rank (N : ℕ) {r b a : ℤ → ℕ}
    (h : ∀ i, r i = b i + a i + a (i-1)) (hlo : a (-1) = 0) (hhi : r (N+1) = 0) :
    alternating N b = alternating N r := by
  have hh : a N = 0 := by
    have e := h (N+1)
    rw [add_sub_cancel_right] at e
    omega
  have he : alternating N r = alternating N b + alternating N a +
      alternating N (fun i => a (i-1)) := by
    simp only [alternating,h,Nat.cast_add,mul_add,sum_add_distrib]
  rw [he,alternating_shift _ _ hlo,show alternating N a = _ from
    sum_range_succ (fun i => (-1:ℤ)^i * (a i : ℤ)) N,hh,Nat.cast_zero,mul_zero,add_zero]
  omega

lemma alternating_cons (N : ℕ) {r b a : ℤ → ℕ} (h : ∀ i, r i = b i + a (i-1))
    (hlo : a (-1) = 0) (hhi : b (N+1) = 0) :
    alternating (N+1) r = alternating N b - alternating N a := by
  have he : alternating (N+1) r = alternating (N+1) b +
      alternating (N+1) (fun i => a (i-1)) := by
    simp only [alternating,h,Nat.cast_add,mul_add,sum_add_distrib]
  rw [he,alternating_shift _ _ hlo,show alternating (N+1) b = _ from
    sum_range_succ (fun i => (-1:ℤ)^i * (b i : ℤ)) (N+1),Nat.cast_succ,hhi,
    Nat.cast_zero,mul_zero,add_zero]
  rfl

lemma alternating_empty (r : ℤ → ℕ) : alternating 0 r = (r 0 : ℤ) := by
  simp [alternating]

lemma finite_sum {g : ℕ → ℤ → ℤ} {s : Finset ℕ}
    (hf : ∀ i ∈ s, (Function.support (g i)).Finite) :
    (Function.support fun n => ∑ i ∈ s, g i n).Finite := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    have hs := ih (fun j hj => hf j (mem_insert_of_mem hj))
    exact ((hf i (mem_insert_self ..)).union hs).subset (Function.support_add _ _)

lemma finsum_over_finite {g : ℕ → ℤ → ℤ} {s : Finset ℕ}
    (hf : ∀ i ∈ s, (Function.support (g i)).Finite) :
    (∑ᶠ n, ∑ i ∈ s, g i n) = ∑ i ∈ s, ∑ᶠ n, g i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, (Function.support (g j)).Finite :=
      fun j hj => hf j (mem_insert_of_mem hj)
    simp only [sum_insert hi]
    rw [finsum_add_distrib (hf i (mem_insert_self ..)) (finite_sum hs),ih hs]

lemma sign_of_even_shift {n : ℤ} {i : ℕ} (h : Even (n+i)) :
    (-1:ℤ)^i = (-1:ℤ)^n.natAbs := by
  rw [Int.even_iff] at h
  rcases Nat.even_or_odd i with hi|hi
  · have hn : Even n.natAbs := Int.natAbs_even.mpr (by
      rw [Int.even_iff]; rw [Nat.even_iff] at hi; omega)
    rw [hi.neg_one_pow,hn.neg_one_pow]
  · have hn : Odd n.natAbs := Int.natAbs_odd.mpr (by
      rw [Int.odd_iff]; rw [Nat.odd_iff] at hi; omega)
    rw [hi.neg_one_pow,hn.neg_one_pow]

theorem alternating_total {b : ℤ → ℤ → ℕ} {β : ℤ → ℕ} {N : ℕ}
    (finite : (Function.support β).Finite)
    (diag : ∀ d, β d = ∑ i ∈ range (N+1), b i (d+i))
    (even : ∀ i n, Odd n → b i n = 0) :
    (Function.support (fun n => alternating N (fun i => b i n))).Finite ∧
    (∑ᶠ n, alternating N (fun i => b i n)) = ∑ᶠ d, (-1:ℤ)^d.natAbs * β d := by
  let a := fun (i : ℕ) (n : ℤ) => (-1:ℤ)^i * (b i n : ℤ)
  let c := fun (i : ℕ) (n : ℤ) => a i (n+i)
  have hc (i) (hi : i ∈ range (N+1)) : (Function.support (c i)).Finite := by
    apply finite.subset
    intro n hn
    rw [Function.mem_support,diag]
    have hb : b i (n+i) ≠ 0 := fun h => hn (by simp [c,a,h])
    have le : b i (n+i) ≤ ∑ j ∈ range (N+1), b j (n+j) :=
      single_le_sum (f := fun j : ℕ => b j (n+j)) (fun _ _ => Nat.zero_le _) hi
    omega
  have ha (i) (hi : i ∈ range (N+1)) : (Function.support (a i)).Finite := by
    have eq : a i = fun n => c i (n-i) := by funext n; simp [c]
    rw [eq]
    exact Hilbert.finite_translate (hc i hi) _
  have he (n) : (-1:ℤ)^n.natAbs * β n = ∑ i ∈ range (N+1), c i n := by
    rw [diag,Nat.cast_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rcases Int.even_or_odd (n+i) with hn|hn
    · exact congrArg (· * (b i (n+i) : ℤ)) (sign_of_even_shift hn).symm
    · simp [c,a,even _ _ hn]
  refine ⟨finite_sum ha,?_⟩
  simp only [he]
  refine (finsum_over_finite ha).trans (Eq.trans ?_ (finsum_over_finite hc).symm)
  exact sum_congr rfl fun i _ => (finsum_comp_equiv (f := a i) (Equiv.addRight (i : ℤ))).symm

end Monodromy.Pure
