module

public import ArbitraryMonodromy.Pell
public import Mathlib.Tactic.Module

@[expose] public section

/-! Exterior calculations for the signed rotation and the commuting unit. -/

noncomputable section
namespace Monodromy.Pell.Exterior
variable {R : Type*} [Ring R] [Algebra ℚ R]

def α (a b c d : R) : R := a*b + a*d + b*c + c*d
def β (a b c d : R) : R := (2:ℚ) • (a*c + b*d)
def ω (a b c d : R) : R := (4:ℚ) • (a*b*(c*d))

structure Frame (a b c d : R) : Prop where
  aa : a*a = 0
  bb : b*b = 0
  cc : c*c = 0
  dd : d*d = 0
  ba : b*a = -(a*b)
  ca : c*a = -(a*c)
  da : d*a = -(a*d)
  cb : c*b = -(b*c)
  db : d*b = -(b*d)
  dc : d*c = -(c*d)

omit [Algebra ℚ R] in
private lemma swap {a b : R} (h : a*b = -(b*a)) (x : R) :
    a*(b*x) = -(b*(a*x)) := by rw [← mul_assoc,h,neg_mul,mul_assoc]
omit [Algebra ℚ R] in
private lemma kill {a : R} (h : a*a = 0) (x : R) : a*(a*x) = 0 :=
  (mul_assoc _ _ _).symm.trans (by rw [h,zero_mul])

namespace Frame
variable {a b c d : R} (h : Frame a b c d)
include h

/-- Order a product of the four generators, cancelling repetitions. -/
local macro "exterior_simp" arg:ident : tactic => `(tactic|
  simp -failIfUnchanged only [α,β,ω,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,mul_neg,
    neg_mul,neg_neg,neg_zero,mul_zero,zero_mul,zero_add,add_zero,smul_zero,
    Frame.aa $arg,Frame.bb $arg,Frame.cc $arg,Frame.dd $arg,Frame.ba $arg,
    Frame.ca $arg,Frame.da $arg,Frame.cb $arg,Frame.db $arg,Frame.dc $arg,
    kill (Frame.aa $arg),kill (Frame.bb $arg),kill (Frame.cc $arg),kill (Frame.dd $arg),
    swap (Frame.ba $arg),swap (Frame.ca $arg),swap (Frame.da $arg),swap (Frame.cb $arg),
    swap (Frame.db $arg),swap (Frame.dc $arg),sub_eq_add_neg])

theorem square₁ : α a b c d * α a b c d = ω a b c d := by
  exterior_simp h
  module

theorem square₂ : β a b c d * β a b c d = (-2:ℚ) • ω a b c d := by
  exterior_simp h
  module

theorem ortho : α a b c d * β a b c d = 0 := by exterior_simp h

theorem ortho' : β a b c d * α a b c d = 0 := by exterior_simp h

omit [Algebra ℚ R] in
theorem rot₁ : α b c d (-a) = α a b c d := by exterior_simp h; abel

theorem rot₂ : β b c d (-a) = β a b c d := by exterior_simp h; module

theorem unit₁ : α (a+b + -d) (b+c+a) (c+d+b) (d + -a+c) =
    (3:ℚ) • α a b c d + (2:ℚ) • β a b c d := by
  exterior_simp h
  module

theorem unit₂ : β (a+b + -d) (b+c+a) (c+d+b) (d + -a+c) =
    (4:ℚ) • α a b c d + (3:ℚ) • β a b c d := by
  exterior_simp h
  module

end Frame

end Monodromy.Pell.Exterior

