module

public import ArbitraryMonodromy.CupRing
public import ArbitraryMonodromy.Quadrics
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Explicit normal forms for the quotient and evaluation in the cup ring. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

namespace Cup
abbrev R := S ⧸ ideal
def q := Ideal.Quotient.mkₐ ℚ ideal
def xx := q (X false)
def yy := q (X true)
def tt := xx^2

lemma xy : xx * yy = 0 := by
  change q (X false) * q (X true) = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
    (show rel₁ ∈ equations by simp [equations]))

lemma yy_sq : 2 * xx^2 + yy^2 = 0 := by
  have he : q rel₂ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (show rel₂ ∈ equations by simp [equations]))
  rw [rel₂,map_add,map_mul,map_pow,map_pow,map_ofNat,map_ofNat] at he
  exact he

lemma xt : tt * xx = 0 := by
  have eq : (2 : ℚ) • (tt * xx) = 0 := by
    rw [Algebra.smul_def (2 : ℚ) (tt*xx),map_ofNat,tt]
    linear_combination xx * yy_sq - yy * xy
  exact (smul_eq_zero.mp eq).resolve_left (by norm_num)

lemma yt : tt * yy = 0 := by
  rw [tt,sq,mul_assoc,xy,mul_zero]

def vectors (i : Bool) : V := if i then f else e
def evaluate : S →ₐ[ℚ] Cup := aeval (fun i => middle (vectors i))

@[simp] lemma eval_X (i : Bool) : evaluate (X i) = middle (vectors i) := aeval_X _ _
@[simp] lemma eval_C (a : ℚ) : evaluate (C a) = ⟨a,0,0⟩ :=
  (evaluate.commutes a).trans (const_def a)

lemma kills : ideal ≤ RingHom.ker evaluate.toRingHom := by
  apply Ideal.span_le.mpr
  intro u hu
  change u ∈ equations at hu
  change evaluate u = 0
  simp [equations] at hu
  rcases hu with rfl | rfl
  · rw [rel₁,map_mul,eval_X,eval_X,product]
    simp [q_apply,vectors,e,f]
  · rw [rel₂,map_add,map_mul,eval_C,map_pow,map_pow,eval_X,eval_X,sq,sq,product,product]
    norm_num [vectors,e,f,q_apply,scalar_def,mul_def,add_def,fundamental]

def fromQuot : R →ₐ[ℚ] Cup := Ideal.Quotient.liftₐ ideal evaluate (fun _ hx => kills hx)

@[simp] lemma from_mk (f : S) : fromQuot (q f) = evaluate f := rfl
@[simp] lemma from_x : fromQuot xx = middle e := by rw [xx,from_mk,eval_X]; rfl
@[simp] lemma from_y : fromQuot yy = middle f := by rw [yy,from_mk,eval_X]; rfl
@[simp] lemma from_t : fromQuot tt = fundamental := by
  rw [tt,map_pow,from_x,sq,product]
  simp [q_apply,e]

def normal (a : Cup) : R :=
  algebraMap ℚ R a.c + algebraMap ℚ R a.mid.1 * xx +
    algebraMap ℚ R a.mid.2 * yy + algebraMap ℚ R a.top * tt

lemma from_normal (a : Cup) : fromQuot (normal a) = a := by
  simp only [normal,map_add,map_mul,AlgHom.commutes,from_x,from_y,from_t]
  ext <;> simp [const_def,middle,fundamental,e,f,add_def,mul_def]

lemma normal_add (a b : Cup) : normal (a+b) = normal a + normal b := by
  simp only [normal,add_def,Prod.fst_add,Prod.snd_add,map_add]
  ring

lemma normal_x (a : Cup) : normal (a * middle e) = normal a * xx := by
  simp [normal,mul_def,middle,e,q_apply]
  have h := xt
  unfold tt at h ⊢
  linear_combination -(algebraMap ℚ R a.mid.2) * xy - (algebraMap ℚ R a.top) * h

lemma normal_y (a : Cup) : normal (a * middle f) = normal a * yy := by
  simp [normal,mul_def,middle,f,q_apply]
  have h := yt
  unfold tt at h ⊢
  rw [map_ofNat]
  linear_combination -(algebraMap ℚ R a.mid.1) * xy - (algebraMap ℚ R a.top) * h -
    (algebraMap ℚ R a.mid.2) * yy_sq

lemma normal_eval (a : S) : normal (evaluate a) = q a := by
  induction a using MvPolynomial.induction_on with
  | C a =>
    rw [eval_C,← MvPolynomial.algebraMap_eq,AlgHom.commutes]
    simp [normal]
  | add a b ha hb => rw [map_add,map_add,normal_add,ha,hb]
  | mul_X a i ha =>
    rw [map_mul,map_mul,eval_X]
    cases i
    · change normal (evaluate a * middle e) = q a * xx
      rw [normal_x,ha]
    · change normal (evaluate a * middle f) = q a * yy
      rw [normal_y,ha]

def quotientEquiv : R ≃ₐ[ℚ] Cup := by
  have h : Function.LeftInverse normal fromQuot := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact normal_eval a
  exact AlgEquiv.ofBijective fromQuot ⟨h.injective,Function.RightInverse.surjective from_normal⟩

end Cup
end Monodromy.Pell
