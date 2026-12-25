module

public import ArbitraryMonodromy.CylinderComm

@[expose] public section

/-! Associativity in the polynomial cone. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

lemma assoc (e : i+j=a) (f : j+l=b) (g : a+l=n)
    (x : Space B i) (y : Space B j) (z : Space B l) :
    mul B g (mul B e x y) z = mul B (show i+b=n by omega) x (mul B f y z) := by
  induction x using induction B with
  | zero => simp
  | add x x' h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | atom s x =>
    induction y using induction B with
    | zero => simp
    | add y y' h h' => simp only [map_add,LinearMap.add_apply,h,h']
    | atom t y =>
      induction z using induction B with
      | zero => simp
      | add z z' h h' => simp only [map_add,h,h']
      | atom u z =>
        cases s with
        | scalar =>
          obtain rfl : a = j := by omega
          obtain rfl : n = b := by omega
          rw [mul_C_left,LinearMap.map_smul₂,mul_C_left]
        | @term i r =>
          cases t with
          | scalar =>
            subst a
            obtain rfl : b = l := by omega
            rw [mul_C_right,mul_C_left,LinearMap.map_smul₂,map_smul]
          | @term j v =>
            cases u with
            | scalar =>
              obtain rfl : n = a := by omega
              subst b
              rw [mul_C_right,mul_C_right,map_smul]
            | @term l w =>
              subst a
              subst b
              subst n
              rw [PP,PP,PP,PP,B.assoc,
                show r+v+1+w+1=r+(v+w+1)+1 by omega]
            | @form l w =>
              subst a
              obtain rfl : b = j+l+1 := by omega
              obtain rfl : n = i+j+l+1 := by omega
              rw [PP,PQ,PQ,map_smul,PQ,pow_add,smul_smul,mul_comm ((-1:ℚ)^i),B.assoc,
                show r+v+1+w+1=r+(v+w+1)+1 by omega]
          | @form j v =>
            cases u with
            | scalar =>
              obtain rfl : n = a := by omega
              subst b
              rw [mul_C_right,mul_C_right,map_smul]
            | @term l w =>
              obtain rfl : a = i+j+1 := by omega
              obtain rfl : b = j+l+1 := by omega
              obtain rfl : n = i+j+l+1 := by omega
              rw [PQ,LinearMap.map_smul₂,QP,QP,PQ,B.assoc,
                show r+v+1+w+1=r+(v+w+1)+1 by omega]
            | @form l w =>
              obtain rfl : a = i+j+1 := by omega
              subst b
              obtain rfl : n = i+j+l+2 := by omega
              rw [PQ,LinearMap.map_smul₂,QQ,smul_zero,QQ,map_zero]
        | @form i r =>
          cases t with
          | scalar =>
            subst a
            obtain rfl : b = l := by omega
            rw [mul_C_right,mul_C_left,LinearMap.map_smul₂,map_smul]
          | @term j v =>
            cases u with
            | scalar =>
              obtain rfl : n = a := by omega
              subst b
              rw [mul_C_right,mul_C_right,map_smul]
            | @term l w =>
              obtain rfl : a = i+j+1 := by omega
              subst b
              obtain rfl : n = i+j+l+1 := by omega
              rw [QP,QP,PP,QP,B.assoc,
                show r+v+1+w+1=r+(v+w+1)+1 by omega]
            | @form l w =>
              obtain rfl : a = i+j+1 := by omega
              obtain rfl : b = j+l+1 := by omega
              obtain rfl : n = i+j+l+2 := by omega
              rw [QP,QQ,PQ,map_smul,QQ,smul_zero]
          | @form j v =>
            cases u with
            | scalar =>
              obtain rfl : n = a := by omega
              subst b
              rw [mul_C_right,mul_C_right,map_smul]
            | @term l w =>
              subst a
              obtain rfl : b = j+l+1 := by omega
              obtain rfl : n = i+j+l+2 := by omega
              rw [QQ,LinearMap.map_zero₂,QP,QQ]
            | @form l w =>
              subst a
              subst b
              obtain rfl : n = i+j+l+3 := by omega
              rw [QQ,LinearMap.map_zero₂,QQ,map_zero]

end Monodromy.PL.Cylinder

