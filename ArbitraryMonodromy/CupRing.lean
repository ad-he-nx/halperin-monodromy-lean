module

public import ArbitraryMonodromy.Pell
public import Mathlib.Algebra.Ring.MinimalAxioms

@[expose] public section

/-! A concrete cup algebra with pieces ℚ, V, ℚ in degrees 0, 2 and 4.
The degree-two product is the given form Q. -/

noncomputable section
namespace Monodromy.Pell
open MvPolynomial Module

@[ext] structure Cup where
  c : ℚ
  mid : V
  top : ℚ

namespace Cup

instance : Zero Cup := ⟨⟨0,0,0⟩⟩
instance : One Cup := ⟨⟨1,0,0⟩⟩
instance : Neg Cup := ⟨fun a => ⟨-a.c,-a.mid,-a.top⟩⟩
instance : Add Cup := ⟨fun a b => ⟨a.c+b.c,a.mid+b.mid,a.top+b.top⟩⟩
instance : Mul Cup := ⟨fun a b =>
  ⟨a.c*b.c,a.c • b.mid + b.c • a.mid,a.c*b.top+b.c*a.top+Q a.mid b.mid⟩⟩

@[simp] lemma zero_def : (0 : Cup) = ⟨0,0,0⟩ := rfl
@[simp] lemma one_def : (1 : Cup) = ⟨1,0,0⟩ := rfl
lemma neg_def (a : Cup) : -a = ⟨-a.c,-a.mid,-a.top⟩ := rfl
lemma add_def (a b : Cup) : a+b = ⟨a.c+b.c,a.mid+b.mid,a.top+b.top⟩ := rfl
lemma mul_def (a b : Cup) : a*b =
    ⟨a.c*b.c,a.c • b.mid + b.c • a.mid,a.c*b.top+b.c*a.top+Q a.mid b.mid⟩ := rfl

instance : CommRing Cup := by
  apply CommRing.ofMinimalAxioms
  all_goals intros; ext <;> simp [neg_def,add_def,mul_def,q_apply] <;> ring

def const : ℚ →+* Cup where
  toFun c := ⟨c,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by simp [add_def]
  map_mul' x y := by simp [mul_def]

instance : Algebra ℚ Cup := const.toAlgebra

lemma const_def (a : ℚ) : algebraMap ℚ Cup a = ⟨a,0,0⟩ := rfl

lemma scalar_def (r : ℚ) (a : Cup) : r • a = ⟨r*a.c,r • a.mid,r*a.top⟩ := by
  rw [Algebra.smul_def,const_def,mul_def]
  simp

def tuples : Cup ≃ₗ[ℚ] ℚ × V × ℚ where
  toFun a := (a.c,a.mid,a.top)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r a := by rw [scalar_def]; rfl

instance : FiniteDimensional ℚ Cup := Module.Finite.equiv tuples.symm

theorem dimension : finrank ℚ Cup = 4 := by
  rw [tuples.finrank_eq]
  norm_num [V,Module.finrank_prod]

def middle (v : V) : Cup := ⟨0,v,0⟩
def fundamental : Cup := ⟨0,0,1⟩

lemma product (v w : V) : middle v * middle w = Q v w • fundamental := by
  simp [middle,fundamental,mul_def,scalar_def]

lemma fundamental_ne : fundamental ≠ 0 := by
  intro h
  exact one_ne_zero (show (1 : ℚ) = 0 from congrArg top h)

end Cup
end Monodromy.Pell
