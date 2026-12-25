module

public import ArbitraryMonodromy.CylinderAssoc
public import ArbitraryMonodromy.CylinderLeibniz

@[expose] public section

/-! The contractible polynomial cone with surjective restriction. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

lemma ev_mul (e : i+j=n) (x : Space B i) (y : Space B j) :
    ev B n (mul B e x y) = B.mul i j n e (ev B i x) (ev B j y) := by
  induction x using induction B with
  | zero => simp
  | add x x' h h' => simp only [map_add,LinearMap.add_apply,h,h']
  | atom s x =>
    induction y using induction B with
    | zero => simp
    | add y y' h h' => simp only [map_add,h,h']
    | atom t y =>
      cases s with
      | scalar =>
        obtain rfl : n = j := by omega
        rw [mul_C_left,ev_C,map_smul,LinearMap.map_smul₂,B.one_mul]
      | @term i r =>
        cases t with
        | scalar =>
          obtain rfl : n = i := by omega
          rw [mul_C_right,ev_C,map_smul,map_smul,B.mul_one]
        | term u => rw [PP,ev_P,ev_P,ev_P]
        | @form j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [PQ,map_smul,ev_Q,ev_Q,smul_zero,map_zero]
      | @form i r =>
        cases t with
        | scalar =>
          subst n
          rw [mul_C_right,ev_C,map_smul,map_smul,B.mul_one]
        | @term j u =>
          obtain rfl : n = i+j+1 := by omega
          rw [QP,ev_Q,ev_Q,LinearMap.map_zero₂]
        | form u => rw [QQ,map_zero,ev_Q,LinearMap.map_zero₂]

def algebra : DGA ℚ where
  obj n := ModuleCat.of ℚ (Space B n)
  d := d B
  dd := dd B
  unit := C B 1
  closed := d_C B _
  mul _ _ _ e := mul B e
  one_mul i x := (mul_C_left B 1 x (by omega)).trans (one_smul _ _)
  mul_one i x := (mul_C_right B 1 x rfl).trans (one_smul _ _)
  comm _ _ := comm B rfl
  assoc _ _ _ := assoc B rfl rfl rfl
  leibniz _ _ := leibniz B rfl

/-- At time zero the polynomial is scalar. Evaluation at time one
surjects onto the boundary algebra in every degree. -/
def cone : B.Cone where
  A := algebra B
  contract := ⟨aug B,h B,aug_C B 1,zero B,succ B⟩
  res :=
    { map := ev B
      map_d := ev_d B
      map_unit := (ev_C B 1).trans (one_smul _ _)
      map_mul := fun _ _ _ e => ev_mul B e }
  onto _ x := ⟨P B 0 x,ev_P B 0 x⟩

end Monodromy.PL.Cylinder

