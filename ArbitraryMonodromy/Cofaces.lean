module

public import ArbitraryMonodromy.SimplexData

@[expose] public section

/-! The coboundary on cochains. Pair the two orderings of a pair of
deleted vertices by an involution on the full double sum. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L M N : System k X}


def omitAt (n i : ℕ) : Fin (n+1) →o Fin (n+2) where
  toFun j := ⟨if j.val < i then j.val else j.val + 1, by split <;> omega⟩
  monotone' := by
    intro x y h
    simp only [Fin.le_def] at h ⊢
    split_ifs <;> omega

lemma omit_val (n i : ℕ) (j : Fin (n+1)) :
    (omitAt n i j).val = if j.val < i then j.val else j.val+1 := rfl

lemma two_faces (n i j : ℕ) (le : i ≤ j) :
    (omitAt (n+1) (j+1)).comp (omitAt n i) =
    (omitAt (n+1) i).comp (omitAt n j) := by
  ext x
  simp only [OrderHom.comp_coe, Function.comp_apply, omit_val]
  split_ifs <;> omega

def d (n : ℕ) (L : System k X) : (S.C n).obj L →ₗ[k] (S.C (n+1)).obj L :=
  ∑ i ∈ range (n+2), (-1 : k)^i • S.pull L (omitAt n i)

lemma d_apply (n : ℕ) (L : System k X) (x : (S.C n).obj L) :
    S.d n L x = ∑ i ∈ range (n+2), (-1 : k)^i • S.pull L (omitAt n i) x := by
  simp only [d,LinearMap.sum_apply,LinearMap.smul_apply]

lemma d_natural (n : ℕ) (f : L ⟶ M) (x : (S.C n).obj L) :
    S.d n M (((S.C n).map f).hom x) = ((S.C (n+1)).map f).hom (S.d n L x) := by
  simp only [d_apply,S.pull_natural,map_sum,map_smul]

def swapFace (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < p.1 then (p.2,p.1-1) else (p.2+1,p.1)

theorem dd (n : ℕ) (L : System k X) (x : (S.C n).obj L) :
    S.d (n+1) L (S.d n L x) = 0 := by
  let f (t : ℕ × ℕ) := (-1 : k)^(t.1+t.2) •
    S.pull L ((omitAt (n+1) t.1).comp (omitAt n t.2)) x
  have cancel (i j : ℕ) (h : i ≤ j) : f (j+1,i) + f (i,j) = 0 := by
    simp only [f,two_faces n i j h,show j + 1 + i = i + j + 1 by omega,
      pow_succ,mul_neg_one,neg_smul,neg_add_cancel]
  have sum : ∑ p ∈ range (n+3) ×ˢ range (n+2), f p = 0 := by
    apply sum_involution (fun p _ => swapFace p)
    · rintro ⟨j,i⟩ _
      change f (j,i) + f (swapFace (j,i)) = 0
      by_cases h : i < j
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        rw [show swapFace (r+1,i) = (i,r) by simp [swapFace,h]]
        exact cancel i r (by omega)
      · rw [show swapFace (j,i) = (i+1,j) by simp [swapFace,h],add_comm (f (j,i))]
        exact cancel j i (by omega)
    · rintro ⟨j,i⟩ _ _
      simp only [swapFace]
      split <;> simp only [ne_eq,Prod.mk.injEq] <;> omega
    · rintro ⟨j,i⟩ hp
      simp only [mem_product,mem_range,swapFace] at hp ⊢
      split <;> simp only <;> omega
    · rintro ⟨j,i⟩ _
      by_cases h : i < j
      · rw [show swapFace (j,i) = (i,j-1) by simp [swapFace,h]]
        simp [swapFace,show ¬ j-1 < i by omega,show j-1+1=j by omega]
      · rw [show swapFace (j,i) = (i+1,j) by simp [swapFace,h]]
        simp [swapFace,show j < i+1 by omega]
  rw [sum_product] at sum
  rw [d_apply (n := n+1),d_apply (n := n)]
  simp only [map_sum,map_smul,Finset.smul_sum,smul_smul,S.pull_comp,← pow_add]
  exact sum

lemma section_closed (u : Global L) : S.d 0 L (S.sectionC 0 u) = 0 := by
  simp [d_apply,Finset.sum_range_succ,S.pull_section]

end Monodromy.LocalSystems.SimplexData
