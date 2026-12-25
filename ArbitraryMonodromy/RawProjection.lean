module

public import ArbitraryMonodromy.RawTotal
public import ArbitraryMonodromy.ClosedWeights

@[expose] public section

/-! Polynomial projection and the inclusion of the even subalgebra. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}

abbrev Ev (t : ι → ℕ) := {a : ι // Even (t a)}
abbrev Od (t : ι → ℕ) := {a : ι // Odd (t a)}
abbrev S (t : ι → ℕ) := MvPolynomial (Ev t) ℚ
def natural (t : ι → ℕ) (a : Ev t) := t a.val
def wt (t : ι → ℕ) := Closed.weights (natural t)
lemma even (t : ι → ℕ) (a) : Even (natural t a) := a.property
abbrev symbol (a : ι) := embed A (t a) (P.x a)

def vars (t : ι → ℕ) (a : ι) : (Closed.free (even t)).obj (t a) :=
  if h : Even (t a) then Closed.variableOf (natural t) ⟨a,h⟩ else 0

def hom := (P.lift (Closed.free (even t)) (vars t)).choose

def poly (n : ℕ) : A.obj n →ₗ[ℚ] S t :=
  (weightedHomogeneousSubmodule ℚ (natural t) n).subtype.comp ((hom P).map n)

lemma poly_homogeneous (x : A.obj n) : IsWeightedHomogeneous (wt t) (poly P n x) n :=
  Closed.integral.mp (((hom P).map n x).property)

lemma poly_even (a : ι) (h : Even (t a)) :
    poly P (t a) (P.x a) = X ⟨a,h⟩ := by
  have he : (hom P).map (t a) (P.x a) = vars t a := (P.lift _ _).choose_spec a
  erw [poly,LinearMap.comp_apply,he,vars,dite_eq_left h]
  rfl

lemma poly_odd (a : ι) (h : Odd (t a)) : poly P (t a) (P.x a) = 0 := by
  have he : (hom P).map (t a) (P.x a) = vars t a := (P.lift _ _).choose_spec a
  erw [poly,LinearMap.comp_apply,he,vars,dite_eq_right (Nat.not_even_iff_odd.mpr h)]
  rfl

lemma poly_unit : poly P 0 A.unit = 1 :=
  congrArg (fun x : (Closed.free (even t)).obj 0 => (x : Closed.Poly (natural t) 0).val)
    (hom P).map_unit

lemma poly_mul (e : i+j=n) (x : A.obj i) (y : A.obj j) :
    poly P n (A.mul _ _ _ e x y) = poly P i x * poly P j y :=
  congrArg (fun x : (Closed.free (even t)).obj n => (x : Closed.Poly (natural t) n).val)
    ((hom P).map_mul _ _ _ e x y)

def augment : Total A →ₗ[ℚ] S t := DirectSum.toModule ℚ ℕ (S t) (poly P)
lemma augment_embed (x : A.obj i) : augment P (embed A i x) = poly P i x := by
  rw [augment,embed,DirectSum.toModule_lof]

lemma augment_mul (x y : Total A) : augment P (x*y) = augment P x * augment P y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,add_mul]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,mul_add]
    | of j y =>
      change augment P (embed A i x * embed A j y) = augment P (embed A i x) * augment P (embed A j y)
      rw [embed_mul A rfl,augment_embed,augment_embed,augment_embed,poly_mul]

def evaluate : S t →ₐ[ℚ] Total A :=
  (Subalgebra.center ℚ (Total A)).val.comp
    (aeval fun a : Ev t => (⟨symbol P a.val,central A a.property _⟩ : Subalgebra.center ℚ (Total A)))

lemma evaluate_X (a : Ev t) : evaluate P (X a) = symbol P a.val := by
  rw [evaluate,AlgHom.comp_apply,aeval_X]; rfl

lemma evaluate_C (r : ℚ) : evaluate P (C r) = r • (1 : Total A) := by
  rw [← algebraMap_eq,(evaluate P).commutes,Algebra.smul_def,mul_one]

lemma augment_evaluate (q : S t) : augment P (evaluate P q) = q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [evaluate_C,map_smul,show (1 : Total A) = embed A 0 A.unit from rfl,augment_embed,poly_unit,
      Algebra.smul_def,mul_one]
    rfl
  | add _ _ h g => rw [map_add,map_add,h,g]
  | mul_X _ a h =>
    rw [map_mul,augment_mul,h,evaluate_X,augment_embed,poly_even P _ a.property]

end Monodromy.PL.Raw

