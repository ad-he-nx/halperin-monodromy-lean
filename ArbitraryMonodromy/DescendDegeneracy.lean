module

public import ArbitraryMonodromy.DescendNormal

@[expose] public section

/-! Elementary repetitions of adjacent vertices. A cochain annihilating
the first j codegeneracies vanishes on an arbitrary simplex operator
which repeats one of these j adjacent pairs. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L : System k X} {n m : ℕ}


def repeatAt (n i : ℕ) (hi : i ≤ n) : Fin (n+2) →o Fin (n+1) where
  toFun x := ⟨if x.val ≤ i then x.val else x.val-1, by split <;> omega⟩
  monotone' := by
    intro x y h
    simp only [Fin.le_def] at h ⊢
    split_ifs <;> omega

lemma repeat_val (i : ℕ) (hi : i ≤ n) (x : Fin (n+2)) :
    (repeatAt n i hi x).val = if x.val ≤ i then x.val else x.val-1 := rfl

def Repeats (f : Fin (n+2) →o Fin (m+1)) (i : ℕ) (hi : i ≤ n) : Prop :=
  f ⟨i,by omega⟩ = f ⟨i+1,by omega⟩

lemma exists_repeat (f : Fin (n+2) →o Fin (m+1)) (hm : m < n+1) :
    ∃ (i : ℕ) (hi : i ≤ n), Repeats f i hi := by
  by_contra! h
  have bound (j : ℕ) (hj : j ≤ n+1) : j ≤ (f ⟨j,by omega⟩).val := by
    induction j with
    | zero => omega
    | succ i ih =>
      have lt : (f ⟨i,by omega⟩).val < (f ⟨i+1,by omega⟩).val :=
        (f.monotone (show (⟨i,by omega⟩ : Fin (n+2)) ≤ ⟨i+1,by omega⟩ from Nat.le_succ i)).lt_of_ne
          (h i (by omega))
      exact lt_of_le_of_lt (ih (by omega)) lt
  have := bound (n+1) le_rfl
  omega

lemma factor_repeat {f : Fin (n+2) →o Fin (m+1)} {i : ℕ} {hi : i ≤ n} (h : Repeats f i hi) :
    (f.comp (omitAt n i)).comp (repeatAt n i hi) = f := by
  apply OrderHom.ext
  funext x
  by_cases e : x.val = i
  · have ex : x = ⟨i,by omega⟩ := Fin.ext e
    have ep : omitAt n i (repeatAt n i hi x) = ⟨i+1,by omega⟩ := by
      apply Fin.ext
      simp only [omit_val,repeat_val,e,le_refl,↓reduceIte,lt_self_iff_false]
    exact (congrArg f ep).trans (h.symm.trans (congrArg f ex.symm))
  · apply congrArg f
    apply Fin.ext
    simp only [omit_val,repeat_val]
    split_ifs <;> omega

lemma cancel_repeat (i : ℕ) (hi : i ≤ n) :
    (repeatAt n i hi).comp (omitAt n i) = OrderHom.id ∧
    (repeatAt n i hi).comp (omitAt n (i+1)) = OrderHom.id := by
  constructor <;> ext x <;> change _ = x.val <;>
    simp only [OrderHom.comp_coe,Function.comp_apply,repeat_val,omit_val] <;>
    split_ifs <;> omega

lemma commute_repeat (i : ℕ) (hi : i ≤ n) (r : ℕ) (hr : i < r) :
    (repeatAt (n+1) i (by omega)).comp (omitAt (n+1) (r+1)) =
      (omitAt n r).comp (repeatAt n i hi) := by
  ext x
  simp only [OrderHom.comp_coe,Function.comp_apply,repeat_val,omit_val]
  split_ifs <;> omega

/-- If the omission is before the first repetition, that repetition
moves one position to the left. -/
lemma earlier_repeat (i r : ℕ) (hi : i ≤ n+1) (hr : r < i) :
    Repeats ((repeatAt (n+1) i hi).comp (omitAt (n+1) r)) (i-1) (by omega) := by
  apply Fin.ext
  simp only [OrderHom.comp_coe,Function.comp_apply,repeat_val,omit_val]
  split_ifs <;> omega

lemma repeat_before (i j r : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≤ j) (hr : r < i) :
    Repeats ((repeatAt n i hi).comp ((omitAt n r).comp (repeatAt n j hj))) (i-1) (by omega) := by
  apply Fin.ext
  simp only [OrderHom.comp_coe,Function.comp_apply,repeat_val,omit_val]
  split_ifs <;> omega

lemma repeat_after (i j r : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hij : i < j) (hr : i+1 < r) :
    Repeats ((repeatAt n i hi).comp ((omitAt n r).comp (repeatAt n j hj))) i hi := by
  apply Fin.ext
  simp only [OrderHom.comp_coe,Function.comp_apply,repeat_val,omit_val]
  split_ifs <;> omega

def PartialNormal (j : ℕ) (x : (S.C (n+1)).obj L) : Prop :=
  ∀ (i : ℕ) (hi : i ≤ n), i < j → S.pull L (repeatAt n i hi) x = 0

variable {S} {j : ℕ} {x : (S.C (n+1)).obj L}

lemma PartialNormal.kill (h : S.PartialNormal j x) {f : Fin (n+2) →o Fin (m+1)}
    {i : ℕ} {hi : i ≤ n} (r : Repeats f i hi) (lt : i < j) : S.pull L f x = 0 := by
  conv => lhs; rw [← factor_repeat r,← S.pull_comp,h i hi lt,map_zero]

lemma PartialNormal.complete (h : S.PartialNormal (n+1) x) : S.Normal x := by
  intro m hm f
  obtain ⟨i,hi,r⟩ := exists_repeat f hm
  exact h.kill r (by omega)

end Monodromy.LocalSystems.SimplexData
