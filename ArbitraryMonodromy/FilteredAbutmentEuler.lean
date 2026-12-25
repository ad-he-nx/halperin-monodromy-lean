module

public import ArbitraryMonodromy.FilteredAbutmentRank

@[expose] public section

/-! A bounded spectral sequence with finite page two has finite
abutment and computes its Euler characteristic. -/

noncomputable section
namespace Monodromy.Filtered
open Module
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k}
    {T : ℤ → ModuleCat.{v} k} (W : ∀ n : ℤ, A.Abutment n (T n)) (h : A.Bounded)
    (fd : ∀ i, FiniteDimensional k (A.E 2 i)) (hf : (Function.support (A.dimension 2)).Finite)

def diagonals : Index ≃ Index where
  toFun i := (i.2,i.1-i.2)
  invFun i := (total i,i.1)
  left_inv i := by ext <;> simp [total]
  right_inv i := by ext <;> simp [total]

include h fd W in
lemma abutment_rank (n : ℤ) (m : ℕ) (p : ℤ)
    (hs : ∀ i ∈ Function.support (A.dimension 2), Stable (↑m+2) i) :
    A.dimension (m+2) (p,n-p) = finrank k ((W n).Gr p) := by
  by_cases he : (p,n-p) ∈ Function.support (A.dimension 2)
  · exact ((W n).diagonal h (hs _ he)).finrank_eq
  have hz : Subsingleton (A.E 2 (p,n-p)) :=
    (finrank_zero_iff (R:=k)).mp (not_not.mp he)
  have he' : Subsingleton (A.E (m+2) (p,n-p)) := advance_zero hz (by omega)
  let r := max 0 (max p (n-p)) + 2
  have hst : Stable r (p,n-p) := by unfold r Stable; simp only;omega
  have hss : Subsingleton (A.E r (p,n-p)) := advance_zero hz (by unfold r; omega)
  have hgr : Subsingleton ((W n).Gr p) := ((W n).diagonal h hst).surjective.subsingleton
  exact ((finrank_zero_iff (R:=k)).mpr he').trans ((finrank_zero_iff (R:=k)).mpr hgr).symm

include h fd hf W in
theorem abutment_euler :
    (Function.support (fun n => finrank k (T n))).Finite ∧
      A.pageEuler 2 = ∑ᶠ n, (-1:ℤ)^n.natAbs * finrank k (T n) := by
  obtain ⟨d,hd⟩ := (hf.image (fun i => max i.1 i.2)).bddAbove
  let m := d.toNat
  have hs : ∀ i ∈ Function.support (A.dimension 2), Stable (↑m+2) i := by
    intro i hi
    have hu : max i.1 i.2 ≤ d := hd (Set.mem_image_of_mem (fun j => max j.1 j.2) hi)
    unfold Stable m
    omega
  have dim (n p : ℤ) : A.dimension (m+2) (p,n-p) = finrank k ((W n).Gr p) :=
    abutment_rank W h fd n m p hs
  obtain ⟨_,hsupp,he⟩ := A.pageEuler_eq fd hf m
  have hv (n : ℤ) : (∑ᶠ p, (A.dimension (m+2) (p,n-p) : ℤ)) = (finrank k (T n) : ℤ) := by
    have := (W n).finite h fd
    simp_rw [dim]
    exact (W n).sum_gr h
  constructor
  · apply (hsupp.image total).subset
    intro n hn
    by_contra hb
    have hz (p : ℤ) : A.dimension (m+2) (p,n-p) = 0 := by
      by_contra hp
      exact hb ⟨(p,n-p),hp,by simp [total]⟩
    have := hv n
    simp [hz] at this
    apply hn
    exact_mod_cast this.symm
  · let f := weightedRank (A.dimension (m+2))
    have ht : (Function.support (f ∘ diagonals)).Finite := by
      rw [Function.support_comp_eq_preimage]
      exact (weightedRank_finite hsupp).preimage diagonals.injective.injOn
    rw [he]
    change (∑ᶠ i, f i) = _
    have hah : (∑ᶠ i, (f ∘ diagonals) i) = ∑ᶠ i, f i := finsum_comp_equiv diagonals
    rw [← hah,finsum_curry _ ht]
    apply finsum_congr
    intro n
    rw [← hv,mul_finsum]
    apply finsum_congr
    intro p
    simp [f,weightedRank,diagonals]

end Monodromy.Filtered
