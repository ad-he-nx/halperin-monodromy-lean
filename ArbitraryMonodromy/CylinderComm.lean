module

public import ArbitraryMonodromy.CylinderProduct

@[expose] public section

/-! Graded symmetry of the cone product. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

lemma comm (e : i+j=n) (x : Space B i) (y : Space B j) :
    mul B e x y = (-1:ℚ)^(i*j) • mul B (show j+i=n by omega) y x := by
  induction x using induction B with
  | zero => simp
  | add x x' h h' =>
    simp only [map_add,LinearMap.add_apply,smul_add,h,h']

  | atom s x =>
    induction y using induction B with
    | zero => simp
    | add y y' h h' =>
      simp only [map_add,LinearMap.add_apply,smul_add,h,h']
  
    | atom t y =>
      cases s with
      | scalar =>
        obtain rfl : n = j := by omega
        change mul B _ (C B x) _ = _
        rw [mul_C_left,mul_C_right,Nat.zero_mul,pow_zero,one_smul]
      | @term i r =>
        cases t with
        | scalar =>
          obtain rfl : n = i := by omega
          rw [mul_C_right,mul_C_left,Nat.mul_zero,pow_zero,one_smul]
        | @term j u =>
          subst n
          rw [PP,PP,B.comm,map_smul,add_comm r u]
        | @form j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [PQ,QP,B.comm,map_smul,add_comm r u,smul_smul,Nat.mul_succ,pow_add,mul_comm]
      | @form i r =>
        cases t with
        | scalar =>
          obtain rfl : n = i+1 := by omega
          rw [mul_C_right,mul_C_left,Nat.mul_zero,pow_zero,one_smul]
        | @term j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [QP,PQ,B.comm,map_smul,add_comm r u,smul_smul,Nat.succ_mul,pow_add,mul_assoc,
            ← mul_pow,neg_one_mul,neg_neg,one_pow,mul_one]
        | form u => rw [QQ,QQ,smul_zero]

end Monodromy.PL.Cylinder

