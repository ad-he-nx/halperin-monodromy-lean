module

public import ArbitraryMonodromy.SingularGeneratorPresentation

@[expose] public section

/-! Partial derivatives in the free graded algebra. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t)
open Shift

open Classical in
def direction (a b : ι) : M A (t a) (t b) :=
  if h : b = a then h.symm ▸ pick A (t a) A.unit else 0

def test (a : ι) : A.GradedHom (algebra A (t a)) :=
  (P.lift (algebra A (t a)) (fun b => (P.x b,direction (A := A) (t := t) a b))).choose

lemma test_gen (a b : ι) :
    (P.test a).map (t b) (P.x b) = (P.x b,direction (A := A) (t := t) a b) :=
  (P.lift (algebra A (t a)) (fun b => (P.x b,direction (A := A) (t := t) a b))).choose_spec b

lemma test_fst (a : ι) (x : A.obj i) : ((P.test a).map i x).1 = x := by
  apply P.ext ((project A (t a)).comp (P.test a)) (GradedHom.id A) _ i x
  exact fun b => congrArg (Prod.fst : Pair A (t a) (t b) → A.obj (t b)) (P.test_gen a b)

def deriv (a : ι) (i : ℕ) : A.obj i →ₗ[k] M A (t a) i :=
  (LinearMap.snd k _ _).comp ((P.test a).map i)

lemma deriv_gen (a b : ι) :
    P.deriv a (t b) (P.x b) = direction (A := A) (t := t) a b :=
  congrArg (Prod.snd : Pair A (t a) (t b) → M A (t a) (t b)) (P.test_gen a b)

lemma deriv_self (a : ι) : P.deriv a (t a) (P.x a) = pick A (t a) A.unit := by
  rw [P.deriv_gen]
  simp [direction]

lemma deriv_other {a b : ι} (h : b ≠ a) : P.deriv a (t b) (P.x b) = 0 := by
  rw [P.deriv_gen]
  simp [direction,h]

lemma deriv_prod (a : ι) (e : i+j=l) (x : A.obj i) (y : A.obj j) :
    P.deriv a l (A.mul i j l e x y) =
      right A (t a) i j l e (P.deriv a i x) y +
      (-1:k)^(i*j) • right A (t a) j i l (by omega) (P.deriv a j y) x := by
  have he := congrArg (Prod.snd : Pair A (t a) l → M A (t a) l)
    ((P.test a).map_mul i j l e x y)
  change P.deriv a l _ = right A (t a) i j l e (P.deriv a i x)
    (((P.test a).map j y).1) + (-1:k)^(i*j) •
      right A (t a) j i l _ (P.deriv a j y) (((P.test a).map i x).1) at he
  rw [test_fst,test_fst] at he
  exact he

def partialAt (a : ι) (e : t a+n=i) : A.obj i →ₗ[k] A.obj n where
  toFun x := P.deriv a i x n ⟨e⟩
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

lemma partial_mul (a : ι) (e : t a+n=i) (y : A.obj n) :
    P.partialAt a e (A.mul (t a) n i e (P.x a) y) = y +
      (-1:k)^(t a*n) • right A (t a) n (t a) i (by omega) (P.deriv a n y) (P.x a) n ⟨e⟩ := by
  change P.deriv a i _ n ⟨e⟩ = _
  rw [P.deriv_prod,P.deriv_self,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    right_apply A (t a) e (pick A (t a) A.unit) y (p := 0) rfl e,pick_self,A.one_mul]

lemma partial_mul_small (a : ι) (e : t a+n=i) (y : A.obj n) (h : n < t a) :
    P.partialAt a e (A.mul (t a) n i e (P.x a) y) = y := by
  rw [P.partial_mul,small A (t a) h (P.deriv a n y),LinearMap.map_zero₂]
  simp

lemma partial_mul_even (a : ι) (e : t a+n=i) (y : A.obj n)
    (h : Even (t a)) (f : t a+j=n) :
    P.partialAt a e (A.mul (t a) n i e (P.x a) y) =
      y + A.mul (t a) j n f (P.x a) (P.partialAt a f y) := by
  rw [P.partial_mul,right_apply A _ _ _ _ f,A.comm_to _ _ (P.x a),
    (h.mul_right n).neg_one_pow,(h.mul_left j).neg_one_pow,one_smul,one_smul]
  rfl

lemma partial_mul_cancel [CharZero k] (a : ι) (h : Even (t a))
    (n : ℕ) (y : A.obj n) (c : ℕ)
    (he : (c:k) • y + P.partialAt a rfl (A.mul (t a) n _ rfl (P.x a) y) = 0) : y = 0 := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    have H (h' : (c:k) • y + y = 0) : y = 0 := by
      have hy : ((↑(c+1)):k) • y = 0 := by
        rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul,h']
      exact (smul_eq_zero.mp hy).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    by_cases hn : n < t a
    · rw [P.partial_mul_small a rfl y hn] at he
      exact H he
    obtain ⟨j,rfl⟩ : ∃ j, n = t a+j := ⟨n-t a,by omega⟩
    rw [P.partial_mul_even a rfl y h rfl,← add_assoc] at he
    have hj : j < t a+j := by have := P.positive a; omega
    have hz : P.partialAt a rfl y = 0 := by
      apply ih j hj _ (c+1)
      rw [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
      have hd := congrArg (P.partialAt a (n := j) rfl) he
      rw [map_add,map_add,map_smul,map_zero] at hd
      exact hd
    rw [hz,map_zero,add_zero] at he
    exact H he

theorem regular [CharZero k] (a : ι) (h : Even (t a)) (e : t a+n=i) :
    Function.Injective (A.mul (t a) n i e (P.x a)) := by
  subst i
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro y hy
  exact P.partial_mul_cancel a h n y 0 (by rw [Nat.cast_zero,zero_smul,hy,map_zero,add_zero])

end Monodromy.PL.DGA.Presentation
