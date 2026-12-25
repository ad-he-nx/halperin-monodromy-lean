module

public import ArbitraryMonodromy.Cylinder
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Termwise integration contracts the cone, and evaluation at one projects to the boundary. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

def atZero : (s : Tag 0) → coeff B s →ₗ[ℚ] ℚ
  | .scalar => LinearMap.id
  | .term _ => 0

def aug := lift B (atZero B)

def integrate (i : ℕ) : (s : Tag (i+1)) → coeff B s →ₗ[ℚ] Space B i
  | .term _ => 0
  | .form r => ((r:ℚ)+1)⁻¹ • (P B (n := i) r)

def h (i : ℕ) : Space B (i+1) →ₗ[ℚ] Space B i := lift B (integrate B i)

lemma h_Q (r : ℕ) (x : B.obj n) : h B n (Q B r x) = ((r:ℚ)+1)⁻¹ • P B r x :=
  lift_put B (integrate B n) (.form r) x

lemma h_P (r : ℕ) (x : B.obj (n+1)) : h B n (P B r x) = 0 :=
  lift_put B (integrate B n) (.term r) x

lemma aug_C (r : ℚ) : aug B (C B r) = r := lift_put B (atZero B) .scalar r
lemma aug_P (r : ℕ) (x : B.obj 0) : aug B (P B r x) = 0 :=
  lift_put B (atZero B) (.term r) x

lemma nonzero (r : ℕ) : (r:ℚ)+1 ≠ 0 := by positivity

lemma hd_P (r : ℕ) (x : B.obj n) : h B n (d B n (P B r x)) = P B r x := by
  rw [d_P,map_add,h_P,map_smul,h_Q,smul_inv_smul₀ (nonzero r),zero_add]

lemma zero (x : Space B 0) : h B 0 (d B 0 x) + aug B x • C B 1 = x := by
  induction x using induction B with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,add_smul,add_add_add_comm,hx,hy]
  | atom s x =>
    cases s with
    | scalar =>
      change h B 0 (d B 0 (C B x)) + aug B (C B x) • C B 1 = C B x
      rw [d_C,map_zero,aug_C,zero_add,← map_smul,smul_eq_mul,mul_one]
    | term r => rw [hd_P,aug_P,zero_smul,add_zero]

lemma succ (n : ℕ) (x : Space B (n+1)) :
    d B n (h B n x) + h B (n+1) (d B (n+1) x) = x := by
  induction x using induction B with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,hx,hy]
  | atom s x =>
    cases s with
    | term r => rw [h_P,map_zero,hd_P,zero_add]
    | form r =>
      rw [h_Q,map_smul,d_P,smul_add,inv_smul_smul₀ (nonzero r),d_Q,map_neg,h_Q]
      abel

def evaluate : ∀ {i} (s : Tag i), coeff B s →ₗ[ℚ] B.obj i
  | _,.scalar => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight B.unit
  | _,.term _ => LinearMap.id
  | _,.form _ => 0

def ev (i : ℕ) := lift B (evaluate B (i := i))
lemma ev_C (r : ℚ) : ev B 0 (C B r) = r • B.unit := lift_put B (evaluate B) .scalar r
lemma ev_P (r : ℕ) (x : B.obj n) : ev B n (P B r x) = x :=
  lift_put B (n := n) (evaluate B) (.term r) x
lemma ev_Q (r : ℕ) (x : B.obj n) : ev B (n+1) (Q B r x) = 0 :=
  lift_put B (n := n+1) (evaluate B) (.form r) x

lemma ev_d (i : ℕ) (x : Space B i) : ev B (i+1) (d B i x) = B.d i (ev B i x) := by
  induction x using induction B with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | atom s x =>
    cases s with
    | scalar => rw [d_C,ev_C,map_zero,map_smul,B.closed,smul_zero]
    | term r => rw [d_P,map_add,ev_P,map_smul,ev_Q,smul_zero,add_zero,ev_P]
    | form r => rw [d_Q,map_neg,ev_Q,neg_zero,ev_Q,map_zero]

end Monodromy.PL.Cylinder

