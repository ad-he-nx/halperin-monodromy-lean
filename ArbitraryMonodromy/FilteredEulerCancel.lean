module

public import ArbitraryMonodromy.FilteredEulerSum

@[expose] public section

/-! Cancellation of defects in consecutive total degrees. -/

namespace Monodromy.Pure

lemma parity_step (n : ℤ) :
    (-1:ℤ)^n.natAbs = -((-1:ℤ)^(n-1).natAbs) := by
  rcases Int.even_or_odd n with h|h
  · have hn : Odd (n-1) := by rw [Int.odd_iff]; rw [Int.even_iff] at h; omega
    rw [(Int.natAbs_even.mpr h).neg_one_pow,(Int.natAbs_odd.mpr hn).neg_one_pow,neg_neg]
  · have hn : Even (n-1) := by rw [Int.even_iff]; rw [Int.odd_iff] at h; omega
    rw [(Int.natAbs_even.mpr hn).neg_one_pow,(Int.natAbs_odd.mpr h).neg_one_pow]

def signed (a : ℤ → ℕ) (n : ℤ) : ℤ := (-1:ℤ)^n.natAbs * a n

lemma signed_finite {a : ℤ → ℕ} (h : (Function.support a).Finite) :
    (Function.support (signed a)).Finite := by
  apply h.subset
  intro i hi
  exact fun e => hi (by simp [signed,e])

theorem signed_cancel {a b e : ℤ → ℕ} (hf : (Function.support a).Finite)
    (he : ∀ n, a n = b n + e (n-1) + e n) :
    (Function.support b).Finite ∧
    (∑ᶠ n, (-1:ℤ)^n.natAbs * a n) = ∑ᶠ n, (-1:ℤ)^n.natAbs * b n := by
  have hb : (Function.support b).Finite := hf.subset (by
    intro i hi
    rw [Function.mem_support] at hi ⊢
    rw [he]; omega)
  have hc : (Function.support e).Finite := hf.subset (by
    intro i hi
    rw [Function.mem_support] at hi ⊢
    rw [he]; omega)
  have eq : signed a = fun n => signed b n - signed e (n-1) + signed e n := by
    funext n
    simp only [signed,he,Nat.cast_add,mul_add]
    conv_lhs => lhs; rhs; lhs; rw [parity_step]
    ring
  have hd := signed_finite hc
  have ht := Hilbert.finite_translate hd 1
  have hd' : (Function.support fun n => signed b n - signed e (n-1)).Finite :=
    ((signed_finite hb).union ht).subset (Function.support_sub _ _)
  refine ⟨hb,?_⟩
  change (∑ᶠ n, signed a n) = ∑ᶠ n, signed b n
  rw [eq,finsum_add_distrib hd' hd,finsum_sub_distrib (signed_finite hb) ht]
  have shift : (∑ᶠ n, signed e (n-1)) = ∑ᶠ n, signed e n :=
    finsum_comp_equiv (Equiv.subRight 1)
  rw [shift,sub_add_cancel]

end Monodromy.Pure
