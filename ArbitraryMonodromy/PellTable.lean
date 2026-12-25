module

public import ArbitraryMonodromy.PellExterior
public import ArbitraryMonodromy.PellComponents

@[expose] public section

/-! The intersection form and a nonzero top class give an embedding of the Pell ring. -/

noncomputable section
namespace Monodromy.Pell.Cup

variable {R : Type*} [Ring R] [Algebra ℚ R] {a b t : R}

structure Table (a b t : R) : Prop where
  aa : a*a = t
  ab : a*b = 0
  ba : b*a = 0
  bb : b*b = (-2:ℚ) • t
  top_ne : t ≠ 0

def evalRing (a b t : R) : Cup →ₗ[ℚ] R where
  toFun x := x.c • (1:R) + x.mid.1 • a + x.mid.2 • b + x.top • t
  map_add' x y := by
    simp only [add_def,Prod.fst_add,Prod.snd_add,add_smul]
    abel
  map_smul' r x := by
    simp only [scalar_def,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul,
      RingHom.id_apply]

lemma eval_apply (x : Cup) :
    evalRing a b t x = x.c • (1:R) + x.mid.1 • a + x.mid.2 • b + x.top • t := rfl
lemma eval_low (r : ℚ) : evalRing a b t (r • (1:Cup)) = r • (1:R) := by
  rw [map_smul]
  simp [eval_apply]
lemma eval_mid (v : V) : evalRing a b t (middle v) = v.1 • a + v.2 • b := by
  simp [eval_apply,middle]
lemma eval_top (r : ℚ) : evalRing a b t (r • fundamental) = r • t := by
  rw [map_smul]
  simp [eval_apply,fundamental]

namespace Table
variable (h : Table a b t)
include h

lemma at_zero : a*t = 0 := by
  have he : (-2:ℚ) • (a*t) = 0 := by rw [← mul_smul_comm,← h.bb,← mul_assoc,h.ab,zero_mul]
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)
lemma ta : t*a = 0 := by rw [← h.aa,mul_assoc,h.aa,h.at_zero]
lemma tb : t*b = 0 := by rw [← h.aa,mul_assoc,h.ab,mul_zero]
lemma bt : b*t = 0 := by rw [← h.aa,← mul_assoc,h.ba,zero_mul]
lemma tt : t*t = 0 := by rw [show t*t = t*(a*a) by rw [h.aa],← mul_assoc,h.ta,zero_mul]

lemma mul (x y : Cup) : evalRing a b t (x*y) = evalRing a b t x * evalRing a b t y := by
  simp only [eval_apply,mul_def,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    q_apply,smul_eq_mul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    h.aa,h.bb,h.ab,h.ba,h.ta,h.tb,h.at_zero,h.bt,h.tt,smul_zero]
  module

lemma injective : Function.Injective (evalRing a b t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [eval_apply] at hx
  have ec := congrArg (· * t) hx
  simp only [add_mul,smul_mul_assoc,one_mul,h.at_zero,h.bt,h.tt,smul_zero,add_zero,zero_mul] at ec
  have hc := (smul_eq_zero.mp ec).resolve_right h.top_ne
  rw [hc,zero_smul,zero_add] at hx
  have ea := congrArg (· * a) hx
  simp only [add_mul,smul_mul_assoc,h.aa,h.ba,h.ta,smul_zero,add_zero,zero_mul] at ea
  have ha := (smul_eq_zero.mp ea).resolve_right h.top_ne
  rw [ha,zero_smul,zero_add] at hx
  have eb := congrArg (· * b) hx
  simp only [add_mul,smul_mul_assoc,h.bb,h.tb,smul_zero,add_zero,zero_mul] at eb
  have hb := (smul_eq_zero.mp eb).resolve_right
    (smul_ne_zero (by norm_num : (-2:ℚ) ≠ 0) h.top_ne)
  rw [hb,zero_smul,zero_add] at hx
  have ht := (smul_eq_zero.mp hx).resolve_right h.top_ne
  exact Cup.ext hc (Prod.ext ha hb) ht

end Table

end Monodromy.Pell.Cup

