module

public import ArbitraryMonodromy.SingularGeneratorRetain

@[expose] public section

/-! Exactness for deletion of a single generator. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

def Multiple (a : ι) (x : A.obj i) : Prop :=
  x = 0 ∨ ∃ (j : ℕ) (e : t a+j=i) (y : A.obj j), A.mul (t a) j i e (P.x a) y = x

variable {P}

lemma Multiple.get {x : A.obj i} (hx : P.Multiple a x) (e : t a+j=i) :
    ∃ y, A.mul (t a) j i e (P.x a) y = x := by
  rcases hx with rfl | ⟨l,h,y,rfl⟩
  · exact ⟨0,map_zero _⟩
  obtain rfl : l = j := by omega
  exact ⟨y,rfl⟩

lemma Multiple.small {x : A.obj i} (hx : P.Multiple a x) (h : i < t a) : x = 0 := by
  rcases hx with rfl | ⟨l,h',y,rfl⟩
  · rfl
  omega

lemma Multiple.add {x y : A.obj i} (hx : P.Multiple a x) (hy : P.Multiple a y) :
    P.Multiple a (x+y) := by
  rcases hx with rfl | ⟨l,h,u,rfl⟩
  · rwa [zero_add]
  obtain ⟨v,rfl⟩ := hy.get h
  exact .inr ⟨_,h,u+v,map_add _ _ _⟩

lemma Multiple.smul {x : A.obj i} (hx : P.Multiple a x) (c : k) :
    P.Multiple a (c • x) := by
  rcases hx with rfl | ⟨l,h,u,rfl⟩
  · exact .inl (smul_zero _)
  exact .inr ⟨_,h,c • u,map_smul _ _ _⟩

lemma Multiple.mul {x : A.obj i} (hx : P.Multiple a x) (e : i+j=n) (y : A.obj j) :
    P.Multiple a (A.mul i j n e x y) := by
  rcases hx with rfl | ⟨l,h,u,rfl⟩
  · exact .inl (LinearMap.map_zero₂ _ _)
  exact .inr ⟨l+j,by omega,_,(A.assoc_to h rfl e _ u y).symm⟩

variable (P)

lemma difference (ha : a ∈ S) (x : A.obj i) :
    P.Multiple a ((P.r S).map i x - (P.r (S \ {a})).map i x) := by
  induction i,x using P.induction with
  | unit => rw [GradedHom.map_unit,GradedHom.map_unit]; exact .inl (sub_self _)
  | gen b =>
    by_cases h : b = a
    · subst b
      rw [P.keep ha,P.discard (by simp : a ∉ S \ {a}),sub_zero]
      exact .inr ⟨0,rfl,A.unit,A.mul_one _ _⟩
    by_cases hb : b ∈ S
    · rw [P.keep hb,P.keep (show b ∈ S \ {a} from ⟨hb,h⟩)]
      exact .inl (sub_self _)
    rw [P.discard hb,P.discard (show b ∉ S \ {a} from fun h' => hb h'.1)]
    exact .inl (sub_self _)
  | zero i => rw [map_zero,map_zero]; exact .inl (sub_self _)
  | add i x y hx hy =>
    rw [map_add,map_add,add_sub_add_comm]
    exact hx.add hy
  | smul i c x hx =>
    rw [map_smul,map_smul,← smul_sub]
    exact hx.smul c
  | mul i j n e x y hx hy =>
    rw [GradedHom.map_mul,GradedHom.map_mul,
      ← sub_add_sub_cancel _ (A.mul i j n e ((P.r (S \ {a})).map i x) ((P.r S).map j y)),
      ← LinearMap.map_sub₂,← map_sub]
    apply (hx.mul _ _).add
    rw [A.comm_to]
    exact (hy.mul _ _).smul _

lemma kernel (ha : a ∈ S) {x : A.obj i} (hx : x ∈ P.part S i)
    (hz : (P.r (S \ {a})).map i x = 0) : P.Multiple a x := by
  have h := P.difference ha x
  rwa [P.mem.mp hx,hz,sub_zero] at h

lemma repeated [CharZero k] (ho : Odd (t a)) :
    A.mul (t a) (t a) _ rfl (P.x a) (P.x a) = 0 := by
  have he := A.comm (t a) (t a) (P.x a) (P.x a)
  rw [(ho.mul ho).neg_one_pow,neg_one_smul] at he
  have hz := eq_neg_iff_add_eq_zero.mp he
  rw [← two_smul k (A.mul (t a) (t a) _ rfl (P.x a) (P.x a))] at hz
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

lemma kills [CharZero k] (ho : Odd (t a)) {x : A.obj i}
    (hx : P.Multiple a x) (e : t a+i=n) : A.mul (t a) i n e (P.x a) x = 0 := by
  rcases hx with rfl | ⟨l,h,u,rfl⟩
  · exact map_zero _
  rw [← A.assoc_to (p := t a+t a) rfl h (by omega) (P.x a) (P.x a) u,
    P.repeated ho,LinearMap.map_zero₂]

lemma odd_reduce [CharZero k] (ha : a ∈ S) (ho : Odd (t a))
    (e : t a+i=n) (x : A.obj i) :
    A.mul (t a) i n e (P.x a) ((P.r S).map i x) =
      A.mul (t a) i n e (P.x a) ((P.r (S \ {a})).map i x) := by
  rw [← sub_eq_zero,← map_sub]
  exact P.kills ho (P.difference ha x) e

lemma lift_even (ha : a ∈ S) {x : A.obj i} (hx : x ∈ P.part S i)
    (hz : (P.r (S \ {a})).map i x = 0) (e : t a+j=i) :
    ∃ y ∈ P.part S j, A.mul (t a) j i e (P.x a) y = x := by
  obtain ⟨y,hy⟩ := (P.kernel ha hx hz).get e
  exact ⟨_,LinearMap.mem_range_self _ y,by
    rw [← P.keep ha,← GradedHom.map_mul,hy,P.mem.mp hx]⟩

lemma lift_odd [CharZero k] (ha : a ∈ S) (ho : Odd (t a))
    {x : A.obj i} (hx : x ∈ P.part S i)
    (hz : (P.r (S \ {a})).map i x = 0) (e : t a+j=i) :
    ∃ y ∈ P.part (S \ {a}) j, A.mul (t a) j i e (P.x a) y = x := by
  obtain ⟨y,hy,he⟩ := P.lift_even ha hx hz e
  exact ⟨_,LinearMap.mem_range_self _ y,by
    rw [← P.odd_reduce ha ho,P.mem.mp hy,he]⟩

lemma read_partial {x : A.obj i} (ha : a ∉ T) (e : t a+i=n) :
    (P.r T).map i (P.partialAt a e (A.mul (t a) i n e (P.x a) x)) =
      (P.r T).map i x := by
  by_cases h : i < t a
  · rw [P.partial_mul_small a e x h]
  obtain ⟨j,hj⟩ : ∃ j, t a+j=i := ⟨i-t a,by omega⟩
  rw [P.partial_mul,Shift.right_apply A _ _ _ _ hj,map_add,map_smul,
    GradedHom.map_mul,P.discard ha,map_zero,smul_zero,add_zero]

lemma odd_inj (ha : a ∉ T) (e : t a+i=n) {x y : A.obj i}
    (hx : x ∈ P.part T i) (hy : y ∈ P.part T i)
    (h : A.mul (t a) i n e (P.x a) x = A.mul (t a) i n e (P.x a) y) : x = y := by
  have he := congrArg (fun z => (P.r T).map i (P.partialAt a e z)) h
  rwa [P.read_partial ha,P.read_partial ha,P.mem.mp hx,P.mem.mp hy] at he

end Monodromy.PL.DGA.Presentation
