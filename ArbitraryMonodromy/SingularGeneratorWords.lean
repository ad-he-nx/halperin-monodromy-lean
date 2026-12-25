module

public import ArbitraryMonodromy.SingularGeneratorExact

@[expose] public section

/-! The length filtration and its interaction with the differential,
projection and partial derivatives. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l p q : ℕ}

inductive Word (A : DGA k) : ∀ {i : ℕ}, ℕ → A.obj i → Prop
  | any {i : ℕ} (x : A.obj i) : Word A 0 x
  | positive {i : ℕ} (hi : 0 < i) (x : A.obj i) : Word A 1 x
  | zero {i p : ℕ} : Word A p (0 : A.obj i)
  | add {i p : ℕ} {x y : A.obj i} : Word A p x → Word A p y → Word A p (x+y)
  | smul {i p : ℕ} (c : k) {x : A.obj i} : Word A p x → Word A p (c • x)
  | mul {i j l p q : ℕ} (e : i+j=l) {x : A.obj i} {y : A.obj j} :
      Word A p x → Word A q y → Word A (p+q) (A.mul i j l e x y)
  | lower {i p q : ℕ} {x : A.obj i} : Word A p x → q ≤ p → Word A q x

def words (A : DGA k) (i p : ℕ) : Submodule k (A.obj i) where
  carrier := {x | A.Word p x}
  add_mem' := Word.add
  zero_mem' := Word.zero
  smul_mem' c _ := Word.smul c

namespace Word

lemma stop {x : A.obj i} (hx : A.Word p x) (h : i < p) : x = 0 := by
  induction hx with
  | any => omega
  | positive => omega
  | zero => rfl
  | add _ _ u v => rw [u h,v h,add_zero]
  | smul _ _ u => rw [u h,smul_zero]
  | @mul i j l p q e x y _ _ u v =>
    by_cases hi : i < p
    · rw [u hi,LinearMap.map_zero₂]
    rw [v (by omega),map_zero]
  | lower _ _ u => exact u (by omega)

lemma decomposed {x : A.obj i} (h : x ∈ A.decomposable i) : A.Word 2 x := by
  suffices A.decomposable i ≤ A.words i 2 from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  exact Word.mul e (Word.positive hi x) (Word.positive hj y)

lemma differential (hm : A.MinimalDifferential) {x : A.obj i} (hx : A.Word p x) :
    A.Word (p+1) (A.d i x) := by
  induction hx with
  | any => exact positive (by omega) _
  | positive hi x => exact decomposed (hm.decomposes _ hi x)
  | zero => rw [map_zero]; exact zero
  | add _ _ u v => rw [map_add]; exact u.add v
  | smul c _ u => rw [map_smul]; exact u.smul c
  | @mul i j l p q e x y hx hy u v =>
    subst l
    rw [A.leibniz]
    exact ((Word.mul _ u hy).lower (by omega)).add ((Word.mul _ hx v).smul _)
  | lower _ _ u => exact u.lower (by omega)

lemma map (f : A.GradedHom A) {x : A.obj i} (hx : A.Word p x) :
    A.Word p (f.map i x) := by
  induction hx with
  | any => exact any _
  | positive hi => exact positive hi _
  | zero => rw [map_zero]; exact zero
  | add _ _ u v => rw [map_add]; exact u.add v
  | smul c _ u => rw [map_smul]; exact u.smul c
  | mul e _ _ u v => rw [GradedHom.map_mul]; exact mul e u v
  | lower _ h u => exact u.lower h

lemma deriv_right (P : A.Presentation t) (a : ι) (e : i+j=l) (h : t a+n=l)
    {x : A.obj i} {y : A.obj j}
    (hx : ∀ r (f : t a+r=i), A.Word (p-1) (P.deriv a i x r ⟨f⟩)) (hy : A.Word q y) :
    A.Word (p+q-1) (Shift.right A (t a) i j l e (P.deriv a i x) y n ⟨h⟩) := by
  by_cases hi : i < t a
  · rw [Shift.small A _ hi (P.deriv a i x),LinearMap.map_zero₂]
    exact zero
  obtain ⟨r,f⟩ : ∃ r, t a+r=i := ⟨i-t a,by omega⟩
  rw [Shift.right_apply A _ _ _ _ f]
  exact (mul _ (hx r f) hy).lower (by omega)

lemma partialAt (P : A.Presentation t) (a : ι)
    {x : A.obj i} (hx : A.Word p x) (n : ℕ) (h : t a+n=i) :
    A.Word (p-1) (P.deriv a i x n ⟨h⟩) := by
  induction hx generalizing n with
  | any => exact any _
  | positive => exact any _
  | zero => rw [map_zero]; exact zero
  | add _ _ u v =>
    rw [map_add,Pi.add_apply,Pi.add_apply]
    exact (u n h).add (v n h)
  | smul c _ u =>
    rw [map_smul,Pi.smul_apply,Pi.smul_apply]
    exact (u n h).smul c
  | @mul i j l p q e x y hx hy u v =>
    rw [P.deriv_prod,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    apply (deriv_right P a e h u hy).add
    exact ((deriv_right P a (show j+i=l by omega) h v hx).smul _).lower (by omega)
  | lower _ _ u => exact (u n h).lower (by omega)

lemma lengths (D i j p : ℕ) (h : p*D < i+j) :
    ∃ a b : ℕ, a+b=p+1 ∧ (a=0 ∨ (a-1)*D < i) ∧ (b=0 ∨ (b-1)*D < j) := by
  induction p generalizing i j with
  | zero =>
    by_cases hi : 0 < i
    · exact ⟨1,0,rfl,.inr (by simpa),.inl rfl⟩
    exact ⟨0,1,rfl,.inl rfl,.inr (by simp at h ⊢; omega)⟩
  | succ p ih =>
    rw [Nat.succ_mul] at h
    by_cases hi : i ≤ D
    · by_cases hi' : i = 0
      · exact ⟨0,p+2,by omega,.inl rfl,.inr (by rw [show p+2-1=p+1 by omega,Nat.succ_mul]; omega)⟩
      exact ⟨1,p+1,by omega,.inr (by simp; omega),.inr (by rw [Nat.add_sub_cancel]; omega)⟩
    obtain ⟨a,b,e,ha,hb⟩ := ih (i-D) j (by omega)
    refine ⟨a+1,b,by omega,.inr ?_,hb⟩
    rw [Nat.add_sub_cancel]
    rcases a with _|a
    · simp; omega
    rw [Nat.succ_mul]
    rw [Nat.add_sub_cancel] at ha
    omega

lemma high (P : A.Presentation t) (D : ℕ) (hD : ∀ a, t a ≤ D)
    (i : ℕ) (x : A.obj i) (p : ℕ) (h : p*D < i) : A.Word (p+1) x := by
  induction i,x using P.induction generalizing p with
  | unit => omega
  | gen a =>
    have hp : p = 0 := by
      by_contra hp
      have := Nat.mul_le_mul_right D (show 1 ≤ p by omega)
      rw [Nat.one_mul] at this
      have := hD a
      omega
    subst p
    exact positive (by have := P.positive a; omega) _
  | zero => exact zero
  | add _ _ _ u v => exact (u p h).add (v p h)
  | smul _ _ _ u => exact (u p h).smul _
  | mul i j n e y z u v =>
    obtain ⟨a,b,he,ha,hb⟩ := lengths D i j p (by omega)
    have h₁ : A.Word a y := by
      rcases a with _|a
      · exact any _
      exact u a (by rw [Nat.add_sub_cancel] at ha; omega)
    have h₂ : A.Word b z := by
      rcases b with _|b
      · exact any _
      exact v b (by rw [Nat.add_sub_cancel] at hb; omega)
    exact (h₁.mul e h₂).lower (by omega)

end Word
end Monodromy.PL.DGA
