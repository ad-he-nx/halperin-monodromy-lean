module

public import ArbitraryMonodromy.FilteredPageRank

@[expose] public section

/-! Signed sums on finite spectral sequences. Adjacent terms in every
page differential cancel, regardless of the length of the differential. -/

noncomputable section
namespace Monodromy.Filtered
open Module
universe u v
variable {k : Type u} [Field k] (A : Filtered.{u,v} k) (r : ℤ)
def weightedRank (a : Index → ℕ) (i : Index) : ℤ := (-1:ℤ)^(i.1+i.2).natAbs * a i

lemma weightedRank_finite {a : Index → ℕ} (h : (Function.support a).Finite) :
    (Function.support (weightedRank a)).Finite := by
  apply h.subset
  intro i hi
  exact fun e => hi (by simp [weightedRank,e])

lemma page_cancel {a b e : Index → ℕ} (hf : (Function.support a).Finite)
    (he : ∀ i, a i = b i + e (i-shiftIndex r) + e i) :
    (Function.support b).Finite ∧ (∑ᶠ i, weightedRank a i) = ∑ᶠ i, weightedRank b i := by
  have hb : (Function.support b).Finite := hf.subset (by
    intro i hi
    rw [Function.mem_support] at hi ⊢
    rw [he]; omega)
  have hc : (Function.support e).Finite := hf.subset (by
    intro i hi
    rw [Function.mem_support] at hi ⊢
    rw [he]; omega)
  have eq : weightedRank a =
      fun i => weightedRank b i - weightedRank e (i-shiftIndex r) + weightedRank e i := by
    funext i
    have ht : (i-shiftIndex r).1+(i-shiftIndex r).2 = i.1+i.2-1 := by
      simp only [shiftIndex,Prod.fst_sub,Prod.snd_sub]
      omega
    simp only [weightedRank,he,Nat.cast_add,mul_add,ht]
    conv_lhs => lhs; rhs; lhs; rw [Pure.parity_step]
    ring
  have hd := weightedRank_finite hc
  have ht : (Function.support fun i => weightedRank e (i-shiftIndex r)).Finite := by
    change (Function.support (weightedRank e ∘ Equiv.subRight (shiftIndex r))).Finite
    rw [Function.support_comp_eq_preimage]
    exact hd.preimage (Equiv.subRight _).injective.injOn
  have hd' : (Function.support fun i => weightedRank b i - weightedRank e (i-shiftIndex r)).Finite :=
    ((weightedRank_finite hb).union ht).subset (Function.support_sub _ _)
  refine ⟨hb,?_⟩
  rw [eq,finsum_add_distrib hd' hd,finsum_sub_distrib (weightedRank_finite hb) ht]
  have shift : (∑ᶠ i, weightedRank e (i-shiftIndex r)) = ∑ᶠ i, weightedRank e i :=
    finsum_comp_equiv (Equiv.subRight _)
  rw [shift,sub_add_cancel]

def pageEuler : ℤ := ∑ᶠ i, weightedRank (A.dimension r) i

theorem pageEuler_eq (fd : ∀ i, FiniteDimensional k (A.E 2 i))
    (hf : (Function.support (A.dimension 2)).Finite) (n : ℕ) :
    (∀ i, FiniteDimensional k (A.E (n+2) i)) ∧
    (Function.support (A.dimension (n+2))).Finite ∧ A.pageEuler 2 = A.pageEuler (n+2) := by
  induction n with
  | zero => exact ⟨fd,hf,rfl⟩
  | succ n ih =>
    rw [show (↑(n+1)+2:ℤ) = n+2+1 by omega]
    obtain ⟨fd',hf',he⟩ := ih
    obtain ⟨hf'',he'⟩ := page_cancel (n+2) hf' (fun i => A.dimension_eq (n+2) i)
    exact ⟨fun i => A.finite_next (n+2) i,hf'',he.trans he'⟩

lemma product_support {a b : ℤ → ℕ}
    (ha : (Function.support a).Finite) (hb : (Function.support b).Finite) :
    (Function.support fun i : Index => a i.1 * b i.2).Finite := by
  apply (ha.prod hb).subset
  intro i hi
  exact ⟨fun h => hi (by simp [h]),fun h => hi (by simp [h])⟩

lemma sign_add (m n : ℤ) :
    (-1:ℤ)^(m+n).natAbs = (-1:ℤ)^m.natAbs * (-1:ℤ)^n.natAbs := by
  rw [← pow_add]
  rcases Nat.even_or_odd (m.natAbs+n.natAbs) with h|h
  · have hn : Even (m+n).natAbs := by
      rw [Nat.even_iff];rw [Nat.even_iff] at h;omega
    rw [h.neg_one_pow,hn.neg_one_pow]
  · have hn : Odd (m+n).natAbs := by
      rw [Nat.odd_iff];rw [Nat.odd_iff] at h;omega
    rw [h.neg_one_pow,hn.neg_one_pow]

lemma product_euler {a b : ℤ → ℕ} (ha : (Function.support a).Finite)
    (hb : (Function.support b).Finite) :
    (∑ᶠ i, weightedRank (fun i : Index => a i.1 * b i.2) i) =
      (∑ᶠ i, Pure.signed a i) * (∑ᶠ i, Pure.signed b i) := by
  classical
  have hp : Function.support (weightedRank (fun i : Index => a i.1 * b i.2)) ⊆
      (↑(ha.toFinset ×ˢ hb.toFinset) : Set Index) := by
    intro i hi
    rw [Finset.mem_coe,Finset.mem_product,ha.mem_toFinset,hb.mem_toFinset]
    exact ⟨fun h => hi (by simp [weightedRank,h]),fun h => hi (by simp [weightedRank,h])⟩
  have hx : Function.support (Pure.signed a) ⊆ (↑ha.toFinset : Set ℤ) := by
    intro i hi
    exact ha.mem_toFinset.mpr (fun h => hi (by simp [Pure.signed,h]))
  have hy : Function.support (Pure.signed b) ⊆ (↑hb.toFinset : Set ℤ) := by
    intro i hi
    exact hb.mem_toFinset.mpr (fun h => hi (by simp [Pure.signed,h]))
  rw [finsum_eq_sum_of_support_subset _ hp,finsum_eq_sum_of_support_subset _ hx,
    finsum_eq_sum_of_support_subset _ hy,Finset.sum_product,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weightedRank,Pure.signed,sign_add,Nat.cast_mul]
  ring

end Monodromy.Filtered
