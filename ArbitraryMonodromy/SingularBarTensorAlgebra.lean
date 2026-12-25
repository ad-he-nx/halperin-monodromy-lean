module

public import ArbitraryMonodromy.SingularBarTensorMul

@[expose] public section

/-! The graded tensor product, regarded as a DGA with zero differential. -/

noncomputable section
namespace Monodromy.PL.Bar.Tensor

variable (A B : DGA ℚ) {i j l p q r n m : ℕ}

def unit := pair A B (rfl : 0+0=0) A.unit B.unit

lemma left_unit (x : Space A B n) : mul A B (Nat.zero_add _) (unit A B) x = x := by
  induction x using induction A B with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy]
  | atom i j e a b =>
    rw [unit,mul_pair_to A B _ e _ (Nat.zero_add i) (Nat.zero_add j),
      A.one_mul,B.one_mul,zero_mul,pow_zero,one_smul]

lemma right_unit (x : Space A B n) : mul A B rfl x (unit A B) = x := by
  induction x using induction A B with
  | zero => rw [LinearMap.map_zero₂]
  | add x y hx hy => rw [LinearMap.map_add₂,hx,hy]
  | atom i j e a b =>
    rw [unit,mul_pair_to A B e _ _ (Nat.add_zero i) (Nat.add_zero j),A.mul_one,B.mul_one,mul_zero,pow_zero,one_smul]

lemma comm (x : Space A B n) (y : Space A B m) :
    mul A B rfl x y = (-1:ℚ)^(n*m) • mul A B (Nat.add_comm _ _) y x := by
  induction x using induction A B with
  | zero => rw [LinearMap.map_zero₂,map_zero,smul_zero]
  | add x z hx hz => rw [LinearMap.map_add₂,map_add,smul_add,hx,hz]
  | atom i j e a b =>
    induction y using induction A B with
    | zero => rw [map_zero,LinearMap.map_zero₂,smul_zero]
    | add x z hx hz => rw [map_add,LinearMap.map_add₂,smul_add,hx,hz]
    | atom p q g c d =>
      rw [mul_pair A B e g,mul_pair_to A B g e _ (Nat.add_comm p i) (Nat.add_comm q j),
        A.comm_to _ a c,B.comm_to _ b d,LinearMap.map_smul₂,map_smul]
      simp only [smul_smul,←pow_add]
      have h : n*m+q*i = j*p + (i*p + j*q) + 2*(q*i) := by subst n m;ring
      rw [h,pow_add _ _ (2*(q*i)),pow_mul _ 2 (q*i),neg_sq,one_pow,one_pow,mul_one]

lemma assoc (x : Space A B n) (y : Space A B m) (z : Space A B l) :
    mul A B rfl (mul A B rfl x y) z =
      mul A B (Nat.add_assoc n m l).symm x (mul A B rfl y z) := by
  induction x using induction A B with
  | zero => rw [LinearMap.map_zero₂,LinearMap.map_zero₂,LinearMap.map_zero₂]
  | add x w hx hw => rw [LinearMap.map_add₂,LinearMap.map_add₂,LinearMap.map_add₂,hx,hw]
  | atom i j e a b =>
    induction y using induction A B with
    | zero => rw [map_zero,LinearMap.map_zero₂,LinearMap.map_zero₂,map_zero]
    | add x w hx hw => rw [map_add,LinearMap.map_add₂,LinearMap.map_add₂,map_add,hx,hw]
    | atom p q g c d =>
      induction z using induction A B with
      | zero => rw [map_zero,map_zero,map_zero]
      | add x w hx hw => rw [map_add,map_add,map_add,hx,hw]
      | atom r s h u v =>
        rw [mul_pair A B e g,LinearMap.map_smul₂,mul_pair A B _ h,
          mul_pair A B g h,map_smul,
          mul_pair_to A B e _ _ (Nat.add_assoc i p r).symm (Nat.add_assoc j q s).symm,
          A.assoc,B.assoc]
        simp only [smul_smul,←pow_add]
        rw [show j*p+(j+q)*r = q*r+j*(p+r) by ring]

def algebra : DGA ℚ where
  obj n := ModuleCat.of ℚ (Space A B n)
  mul _ _ _ e := mul A B e
  unit := unit A B
  d _ := 0
  dd _ _ := rfl
  closed := rfl
  one_mul _ := left_unit A B
  mul_one _ := right_unit A B
  comm _ _ := comm A B
  assoc _ _ _ := assoc A B
  leibniz _ _ _ _ := by
    rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.map_zero₂,
      map_zero,smul_zero,add_zero]

end Monodromy.PL.Bar.Tensor
