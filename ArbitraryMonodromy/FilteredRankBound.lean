module

public import ArbitraryMonodromy.FilteredAbutmentRank

@[expose] public section

/-! Termwise bounds on the abutment and a criterion for the absence
of differentials across a specified degree. -/

noncomputable section
namespace Monodromy.Filtered
open Module
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k}
    {T : ModuleCat.{v} k} {r s n : ℤ} {i : Index}

lemma rank_decrease (fd : FiniteDimensional k (A.E r i)) (hs : r ≤ s) :
    FiniteDimensional k (A.E s i) ∧ A.dimension s i ≤ A.dimension r i := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, s = r+m := ⟨(s-r).toNat,by omega⟩
  clear hs
  induction m with
  | zero => rw [Nat.cast_zero,add_zero];exact ⟨fd,le_rfl⟩
  | succ m ih =>
    rw [show (r + ↑(m+1):ℤ) = r+m+1 by omega]
    obtain ⟨fin,le⟩ := ih
    have := A.dimension_eq (r+m) i
    exact ⟨A.finite_next _ _,by omega⟩

namespace Abutment
variable (W : A.Abutment n T) (h : A.Bounded)

include h in
lemma grade_le (p : ℤ) (fd : FiniteDimensional k (A.E r (p,n-p))) :
    finrank k (W.Gr p) ≤ A.dimension r (p,n-p) := by
  let s := max r (max p (n-p) + 2)
  have he : Stable s (p,n-p) := by unfold Stable s; simp only;omega
  rw [← (W.diagonal h he).finrank_eq]
  exact (rank_decrease fd (le_max_left r _)).2

include h in
lemma equal_quiet (p : ℤ) (fd : FiniteDimensional k (A.E 2 (p,n-p)))
    (he : finrank k (W.Gr p) = A.dimension 2 (p,n-p)) (hr : 2 ≤ r) :
    A.outMap r (p,n-p) = 0 := by
  obtain ⟨ft,le⟩ := rank_decrease fd hr
  have ha := A.dimension_eq r (p,n-p)
  have hb := W.grade_le h p (A.finite_next r (p,n-p))
  have hz : A.outRank r (p,n-p) = 0 := by omega
  have hi : Subsingleton (LinearMap.range (A.outMap r (p,n-p))) :=
    (finrank_zero_iff (R:=k)).mp hz
  exact LinearMap.ext (fun x => congrArg Subtype.val
    (hi.elim ((A.outMap r (p,n-p)).rangeRestrict x) 0))

variable {J : Type*} {B : J → Filtered.{u,v} k} {j : J}

lemma collapse_rank (U : (B j).Abutment n T) (hb : (B j).Bounded)
    (collapse : Pages.Collapse (family B)) (p : ℤ) :
    finrank k (U.Gr p) = (B j).dimension 2 (p,n-p) := by
  generalize he : n-p = q
  have hn : n = total (p,q) := by unfold total;simp only;omega
  subst n
  exact (U.graded_of_collapse (i:=(p,q)) hb collapse).finrank_eq.symm

include h in
lemma sum_gr_nat {n : ℕ} (W : A.Abutment n T) [FiniteDimensional k T] :
    (∑ p ∈ Finset.range (n+1), finrank k (W.Gr p)) = finrank k T := by
  have he := W.sum_level (n+1)
  rw [W.bounded h (by omega),finrank_bot,add_zero] at he
  exact he

end Abutment
end Monodromy.Filtered
