module

public import ArbitraryMonodromy.DescendRationalTotal

@[expose] public section

/-! For finite-dimensional cohomology the Euler characteristic is
the usual finite alternating sum of Betti numbers. In even degrees
only, it is the dimension of the total cohomology algebra. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.Fib Module Monodromy.Pure
variable {Y : Type} [TopologicalSpace Y]

theorem euler_sum (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (h : ∀ i ≥ n, Subsingleton (H ℚ Y i)) :
    euler (numbers ℚ Y) =
      ∑ i ∈ Finset.range n, (-1:ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ) := by
  let s := (Finset.range n).image (Nat.cast : ℕ → ℤ)
  unfold euler
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · rw [Finset.sum_image (Nat.cast_injective (R:=ℤ)).injOn]
    rfl
  · intro j hj
    cases j with
    | negSucc i => exact (hj (mul_zero _)).elim
    | ofNat i =>
      by_cases hi : i < n
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
      have := h i (not_lt.mp hi)
      apply False.elim
      apply hj
      change (-1:ℤ)^i * (finrank ℚ (H ℚ Y i) : ℤ) = 0
      rw [finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]

theorem euler_total [FiniteDimensional ℚ (Total ℚ Y)]
    (even : ∀ n : ℕ, Odd n → Subsingleton (H ℚ Y n)) :
    euler (numbers ℚ Y) = (finrank ℚ (Total ℚ Y) : ℤ) := by
  have hh := (TotalDimension.finite_iff (H ℚ Y)).mp inferInstance
  have fin := hh.1
  obtain ⟨n,h⟩ := TotalDimension.bounded _ hh.2
  rw [euler_sum Y n h,TotalDimension.rank _ n h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.even_or_odd i with e|e
  · rw [e.neg_one_pow,one_mul]
  have := even i e
  rw [finrank_zero_of_subsingleton,Nat.cast_zero,mul_zero]

lemma CompleteIntersection.euler_dimension (c : CompleteIntersection Y) :
    euler (numbers ℚ Y) = (finrank ℚ (Total ℚ Y) : ℤ) := by
  obtain ⟨R,_,_,M,w,ev⟩ := c
  have := w.finite
  have : FiniteDimensional ℚ (Total ℚ Y) := M.equiv.symm.finiteDimensional
  apply euler_total
  intro n hn
  exact CompleteIntersection.odd ⟨R,_,_,M,w,ev⟩ n hn

end Monodromy.PL
