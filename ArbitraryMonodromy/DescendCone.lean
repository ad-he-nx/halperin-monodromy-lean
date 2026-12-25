module

public import ArbitraryMonodromy.Cofaces

@[expose] public section

/-! Alternating cochains of ordered vertex lists, with a contraction
obtained by coning from a point. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open LocalSystems.SimplexData Finset
universe u v w
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {n : ℕ}

abbrev Vert (A : Type v) (n : ℕ) := Fin (n+1) → A
abbrev Co (k : Type u) (A : Type v) (n : ℕ) := Vert A n → k

def face (v : Vert A (n+1)) (i : ℕ) : Vert A n := v ∘ omitAt n i

def δ : Co k A n →ₗ[k] Co k A (n+1) :=
  ∑ i ∈ range (n+2), (-1 : k)^i • LinearMap.funLeft k k (fun v => face v i)

lemma δ_apply (f : Co k A n) (v : Vert A (n+1)) :
    δ f v = ∑ i ∈ range (n+2), (-1 : k)^i • f (face v i) := by
  let ev : Co k A (n+1) →ₗ[k] k := LinearMap.proj v
  change ev (δ f) = _
  simp only [δ,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  rfl

theorem dd (x : Co k A n) : δ (δ x) = 0 := by
  funext v
  let f (t : ℕ × ℕ) := (-1 : k)^(t.1+t.2) •
    x (v ∘ ((omitAt (n+1) t.1).comp (omitAt n t.2)))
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
  simp only [δ_apply,Finset.smul_sum,smul_smul,← pow_add]
  exact sum

def cone (b : A) : Co k A (n+1) →ₗ[k] Co k A n :=
  LinearMap.funLeft k k (fun v => Fin.cons b v)

lemma cone_apply (b : A) (f : Co k A (n+1)) (v : Vert A n) :
    cone b f v = f (Fin.cons b v) := rfl

lemma face_cons_zero (b : A) (v : Vert A n) : face (Fin.cons b v) 0 = v := by
  funext j
  change (Fin.cons b v : Vert A _) (omitAt n 0 j) = _
  rw [show omitAt n 0 j = j.succ from rfl,Fin.cons_succ]

lemma face_cons_succ (b : A) (v : Vert A (n+1)) (i : ℕ) :
    face (Fin.cons b v) (i+1) = Fin.cons b (face v i) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · change (Fin.cons b v : Vert A _) (omitAt (n+1) (i+1) 0) = _
    rw [show omitAt (n+1) (i+1) 0 = 0 by ext; simp [omit_val],Fin.cons_zero,Fin.cons_zero]
  · change (Fin.cons b v : Vert A _) (omitAt (n+1) (i+1) j.succ) = _
    rw [show omitAt (n+1) (i+1) j.succ = (omitAt n i j).succ by
          ext; simp only [omit_val,Fin.val_succ]; split_ifs <;> omega,Fin.cons_succ,Fin.cons_succ]
    rfl

lemma cone_δ (b : A) (f : Co k A (n+1)) : cone b (δ f) = f - δ (cone b f) := by
  funext v
  rw [cone_apply,δ_apply,sum_range_succ',Pi.sub_apply,δ_apply]
  simp only [face_cons_zero,face_cons_succ,pow_zero,one_smul,pow_succ,
    mul_neg_one,neg_smul,sum_neg_distrib,cone_apply]
  abel

lemma cone_δ_zero (b : A) (f : Co k A 0) :
    cone b (δ f) = f - fun _ => f (fun _ => b) := by
  funext v
  rw [cone_apply,δ_apply,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,
    face_cons_zero,pow_zero,one_smul,pow_one,neg_one_smul,Pi.sub_apply,sub_eq_add_neg]
  have e : face (Fin.cons b v) 1 = fun _ => b := by
    funext j
    rw [show j = 0 by omega]
    rfl
  rw [e]

lemma δ_const (a : k) : δ (fun _ : Vert A 0 => a) = 0 := by
  funext v
  simp [δ_apply,sum_range_succ]

end Monodromy.Singular.Subdivision
