module

public import ArbitraryMonodromy.StandardFaces

@[expose] public section

/-! Extension from the boundary and the cone on a strictly increasing face. -/

noncomputable section
namespace Monodromy.PL.Standard
open CategoryTheory Singular LocalSystems LocalSystems.SimplexData Convexity Finset
variable {k : Type} [Field k] {p q n i j t : ℕ}

lemma le (f : Face q p) : q ≤ p := by
  have he := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at he
  omega

lemma eq_id (f : Face p p) : f = RelEmbedding.refl (· ≤ ·) :=
  RelEmbedding.ext (congrFun f.strictMono.eq_id)

theorem extend (k : Type) [Field k] : (diagram k).Extend := by
  intro p n b hb
  by_cases hn : n < p
  · let z : Vec k p n := fun a => b n hn a (RelEmbedding.refl (· ≤ ·))
    refine ⟨z,?_⟩
    intro q hq f
    funext a
    rcases (le a).eq_or_lt with he|hl
    · subst q
      rw [eq_id a]
      rfl
    · exact (congrFun (hb q hq f n hl a) (RelEmbedding.refl (· ≤ ·))).symm
  · refine ⟨0,fun q hq f => ?_⟩
    funext a
    exact (hn (lt_of_le_of_lt (le a) hq)).elim

def vertex (p : ℕ) : Face 0 p :=
  OrderEmbedding.ofStrictMono (fun _ => 0) (by intro a b h; omega)

def up (f : Face n p) (h : f 0 ≠ 0) : Face (n+1) p :=
  OrderEmbedding.ofStrictMono (Fin.cons (α := fun _ => Fin (p+1)) 0 f) (by
    intro a b
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => intro he; exact (lt_irrefl _ he).elim
      | succ b =>
        intro _
        simp only [Fin.cons_zero,Fin.cons_succ]
        exact lt_of_lt_of_le (Fin.pos_of_ne_zero h) (f.monotone (Fin.zero_le b))
    | succ a =>
      cases b using Fin.cases with
      | zero => intro he; exact (not_lt_of_ge (Fin.zero_le _) he).elim
      | succ b =>
        intro he
        simp only [Fin.cons_succ]
        exact f.strictMono (Fin.succ_lt_succ_iff.mp he))

lemma up_zero (f : Face n p) (h : f 0 ≠ 0) : up f h 0 = 0 := rfl
lemma up_succ (f : Face n p) (h : f 0 ≠ 0) (i : Fin (n+1)) : up f h i.succ = f i := rfl

lemma drop_zero (i : Fin (n+1)) : dropFace n 0 i = i.succ := by
  apply Fin.ext
  change (omitAt n 0 i).val = _
  simp [omit_val]

lemma drop_succ (j : ℕ) (i : Fin (n+1)) :
    dropFace (n+1) (j+1) i.succ = (dropFace n j i).succ := by
  apply Fin.ext
  change (omitAt (n+1) (j+1) i.succ).val = (omitAt n j i).val+1
  simp only [omit_val,Fin.val_succ]
  split_ifs <;> omega

lemma drop_keep (n j : ℕ) : dropFace n (j+1) 0 = 0 := by
  apply Fin.ext
  change (omitAt n (j+1) 0).val = _
  simp [omit_val]

lemma up_tail (f : Face n p) (h : f 0 ≠ 0) :
    (dropFace n 0).trans (up f h) = f := by
  apply RelEmbedding.ext
  intro i
  change up f h (dropFace n 0 i) = f i
  rw [drop_zero,up_succ]

lemma tail_pos (f : Face (n+1) p) : ((dropFace n 0).trans f) 0 ≠ 0 := by
  change f (dropFace n 0 0) ≠ 0
  rw [drop_zero]
  exact (lt_of_le_of_lt (Fin.zero_le (f 0)) (f.strictMono (Fin.succ_pos 0))).ne'

lemma tail_up (f : Face (n+1) p) (h : f 0 = 0) :
    up ((dropFace n 0).trans f) (tail_pos f) = f := by
  apply RelEmbedding.ext
  intro i
  cases i using Fin.cases with
  | zero => exact h.symm
  | succ i =>
    rw [up_succ]
    change f (dropFace n 0 i) = _
    rw [drop_zero]

lemma face_pos (f : Face (n+1) p) (h : f 0 ≠ 0) (j : ℕ) :
    ((dropFace n j).trans f) 0 ≠ 0 :=
  (lt_of_lt_of_le (Fin.pos_of_ne_zero h) (f.monotone (Fin.zero_le _))).ne'

lemma up_face (f : Face (n+1) p) (h : f 0 ≠ 0) (j : ℕ) :
    (dropFace (n+1) (j+1)).trans (up f h) =
      up ((dropFace n j).trans f) (face_pos f h j) := by
  apply RelEmbedding.ext
  intro i
  change up f h (dropFace (n+1) (j+1) i) = _
  cases i using Fin.cases with
  | zero => rw [drop_keep]; rfl
  | succ i => rw [drop_succ,up_succ]; rfl

end Monodromy.PL.Standard

