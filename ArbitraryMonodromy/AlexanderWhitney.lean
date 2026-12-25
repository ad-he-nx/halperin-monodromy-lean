module

public import ArbitraryMonodromy.Cofaces

@[expose] public section

/-! The two faces meeting at vertex a compute the Alexander–Whitney
product with arbitrary pairings of local coefficient systems. -/

noncomputable section
namespace Monodromy.LocalSystems.SimplexData
open CategoryTheory Finset
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (S : SimplexData.{u,v,w} k X) {L M N : System k X}


variable {a b t : ℕ}

def front (e : a+b=t) : Fin (a+1) →o Fin (t+1) where
  toFun i := ⟨i.val,by omega⟩
  monotone' := fun _ _ h => h

def back (e : a+b=t) : Fin (b+1) →o Fin (t+1) where
  toFun i := ⟨a+i.val,by omega⟩
  monotone' := fun _ _ h => Nat.add_le_add_left h a

lemma front_val (e : a+b=t) (i) : (front e i).val = i.val := rfl
lemma back_val (e : a+b=t) (i) : (back e i).val = a+i.val := rfl

lemma first_front (e : a+b=t) (i : ℕ) :
    (omitAt t i).comp (front e) =
      (front (show a+1+b=t+1 by omega)).comp (omitAt a i) := by
  ext j
  rfl

lemma first_back (e : a+b=t) (i : ℕ) (h : i ≤ a) :
    (omitAt t i).comp (back e) = back (show a+1+b=t+1 by omega) := by
  ext j
  change (if a+j.val < i then a+j.val else a+j.val+1) = a+1+j.val
  split <;> omega

lemma last_front (e : a+b=t) (j : ℕ) :
    (omitAt t (a+1+j)).comp (front e) = front (show a+(b+1)=t+1 by omega) := by
  ext i
  change (if i.val < a+1+j then i.val else i.val+1) = i.val
  split <;> omega

lemma last_back (e : a+b=t) (j : ℕ) :
    (omitAt t (a+1+j)).comp (back e) =
      (back (show a+(b+1)=t+1 by omega)).comp (omitAt b (j+1)) := by
  ext i
  change (if a+i.val < a+1+j then a+i.val else a+i.val+1) =
    a + (if i.val < j+1 then i.val else i.val+1)
  split_ifs <;> omega

lemma middle_front (e : a+b=t) :
    (front (show a+1+b=t+1 by omega)).comp (omitAt a (a+1)) =
      front (show a+(b+1)=t+1 by omega) := by
  ext i
  simp only [OrderHom.comp_coe,Function.comp_apply,front_val,omit_val]
  split <;> omega

lemma middle_back (e : a+b=t) :
    (back (show a+(b+1)=t+1 by omega)).comp (omitAt b 0) =
      back (show a+1+b=t+1 by omega) := by
  ext i
  simp only [OrderHom.comp_coe,Function.comp_apply,back_val,omit_val]
  split <;> omega

def cup (c : Pair L M N) (a b t : ℕ) (e : a+b=t) :
    (S.C a).obj L →ₗ[k] (S.C b).obj M →ₗ[k] (S.C t).obj N :=
  (S.mul c t).compl₁₂ (S.pull L (front e)) (S.pull M (back e))

lemma cup_natural {L' M' N' : System k X} {c : Pair L M N} {c' : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'} (sq : Square c c' f g h)
    (a b t : ℕ) (e : a+b=t) (x : (S.C a).obj L) (y : (S.C b).obj M) :
    ((S.C t).map h).hom (S.cup c a b t e x y) =
      S.cup c' a b t e (((S.C a).map f).hom x) (((S.C b).map g).hom y) := by
  simp only [cup,LinearMap.compl₁₂_apply,S.pull_natural,S.mul_natural sq]

lemma left (c : Pair L M N) (a : ℕ) (u : Global L) (x : (S.C a).obj M) :
    S.cup c 0 a a (zero_add a) (S.sectionC 0 u) x = ((S.C a).map (c.left u)).hom x := by
  have he : back (zero_add a) = OrderHom.id := by ext i; simp [back]
  rw [cup,LinearMap.compl₁₂_apply,S.pull_section,he,S.pull_id,S.left_unit]

lemma right (c : Pair L M N) (a : ℕ) (x : (S.C a).obj L) (v : Global M) :
    S.cup c a 0 a (add_zero a) x (S.sectionC 0 v) = ((S.C a).map (c.right v)).hom x := by
  have he : front (add_zero a) = OrderHom.id := by ext i; rfl
  rw [cup,LinearMap.compl₁₂_apply,S.pull_section,he,S.pull_id,S.right_unit]

end Monodromy.LocalSystems.SimplexData
