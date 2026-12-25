module

public import ArbitraryMonodromy.CylinderComm

@[expose] public section

/-! The differential is a graded derivation. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

lemma leibniz (e : i+j=n) (x : Space B i) (y : Space B j) :
    d B n (mul B e x y) =
      mul B (show i+1+j=n+1 by omega) (d B i x) y +
        (-1:ℚ)^i • mul B (show i+(j+1)=n+1 by omega) x (d B j y) := by
  induction x using induction B with
  | zero => simp
  | add x x' h h' => simp only [map_add,LinearMap.add_apply,smul_add,h,h']; abel
  | atom s x =>
    induction y using induction B with
    | zero => simp
    | add y y' h h' => simp only [map_add,smul_add,h,h']; abel
    | atom t y =>
      cases s with
      | scalar =>
        obtain rfl : n = j := by omega
        rw [mul_C_left,d_C,LinearMap.map_zero₂,zero_add,mul_C_left,map_smul,pow_zero,one_smul]
      | @term i r =>
        cases t with
        | scalar =>
          subst n
          rw [mul_C_right,d_C,map_zero,smul_zero,add_zero (M := Space B _),mul_C_right,map_smul]
          rfl
        | @term j u =>
          subst n
          rw [PP,d_P,B.leibniz,map_add,map_smul,d_P,d_P,LinearMap.map_add₂,
            LinearMap.map_smul₂,map_add,map_smul,PP,QP,PP,PQ,smul_add,smul_comm ((u:ℚ)+1),
            smul_smul,←mul_pow,neg_one_mul,neg_neg,one_pow,one_smul]
          push_cast
          module
        | @form j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [PQ,map_smul,d_Q,B.leibniz,map_add,map_smul,d_P,d_Q,LinearMap.map_add₂,
            LinearMap.map_smul₂,QQ,smul_zero,add_zero,PQ,map_neg,PQ,pow_succ]
          module
      | @form i r =>
        cases t with
        | scalar =>
          subst n
          rw [mul_C_right,d_C,map_zero,smul_zero,add_zero (M := Space B _),mul_C_right,map_smul]
        | @term j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [QP,d_Q,B.leibniz,map_add,map_smul,d_Q,d_P,LinearMap.map_neg₂,QP,
            map_add,map_smul,QQ,smul_zero,add_zero,QP,pow_succ]
          module
        | @form j u =>
          rw [QQ,map_zero,d_Q,d_Q,LinearMap.map_neg₂,map_neg,QQ,QQ,neg_zero,smul_zero,add_zero]

end Monodromy.PL.Cylinder

