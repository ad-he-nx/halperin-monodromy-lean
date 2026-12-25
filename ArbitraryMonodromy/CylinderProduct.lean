module

public import ArbitraryMonodromy.CylinderContract

@[expose] public section

/-! Multiplication in polynomial differential forms with dt written on the left. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

def subst (e : i = j) : Space B i →ₗ[ℚ] Space B j := e ▸ LinearMap.id

def atomMul : ∀ {i j n} (_e : i+j=n) (s : Tag i) (t : Tag j),
    coeff B s →ₗ[ℚ] coeff B t →ₗ[ℚ] Space B n
  | _,_,_,e,.scalar,t => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      ((subst B (by omega)).comp (put B t))
  | _,_,_,e,.term r,.scalar => ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      ((subst B (by omega)).comp (P B r))).flip
  | _,_,_,e,.form r,.scalar => ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
      ((subst B (by omega)).comp (Q B r))).flip
  | i,j,n,e,.term r,.term s =>
      (B.mul i j n e).compr₂ (P B (r+s+1))
  | i,j+1,n,e,.term r,.form s =>
      (-1:ℚ)^i • (B.mul i j (i+j) rfl).compr₂
        ((subst B (show i+j+1=n by omega)).comp (Q B (r+s+1)))
  | i+1,j,n,e,.form r,.term s =>
      (B.mul i j (i+j) rfl).compr₂
        ((subst B (show i+j+1=n by omega)).comp (Q B (r+s+1)))
  | _,_,_,_,.form _,.form _ => 0

def mul (e : i+j=n) : Space B i →ₗ[ℚ] Space B j →ₗ[ℚ] Space B n :=
  bilinear B (atomMul B e)

lemma mul_atom (e : i+j=n) (s : Tag i) (t : Tag j) (x y) :
    mul B e (put B s x) (put B t y) = atomMul B e s t x y := bilinear_put B _ _ _ _ _

lemma mul_C_left (r : ℚ) (x : Space B i) (e : 0+i=i) :
    mul B e (C B r) x = r • x := by
  induction x using induction B with
  | zero => rw [map_zero,smul_zero]
  | add x y hx hy => rw [map_add,smul_add,hx,hy]
  | atom s x => rw [mul_atom]; rfl

lemma mul_C_right (r : ℚ) (x : Space B i) (e : i+0=i) :
    mul B e x (C B r) = r • x := by
  induction x using induction B with
  | zero => rw [LinearMap.map_zero₂,smul_zero]
  | add x y hx hy => rw [LinearMap.map_add₂,smul_add,hx,hy]
  | atom s x =>
    cases s with
    | scalar =>
      change mul B _ (C B x) (C B r) = _
      rw [mul_C_left,← map_smul]
      change C B ((x:ℚ)*r) = r • C B x
      rw [mul_comm,← map_smul,smul_eq_mul]
    | term _ => rw [mul_atom]; rfl
    | form _ => rw [mul_atom]; rfl

lemma PP (e : i+j=n) (r s : ℕ) (x : B.obj i) (y : B.obj j) :
    mul B e (P B r x) (P B s y) = P B (r+s+1) (B.mul _ _ _ e x y) := by
  rw [mul_atom]; rfl

lemma PQ (e : i+(j+1)=n+1) (r s : ℕ) (x : B.obj i) (y : B.obj j) :
    mul B e (P B r x) (Q B s y) =
      (-1:ℚ)^i • Q B (r+s+1) (B.mul i j n (by omega) x y) := by
  obtain rfl : n = i+j := by omega
  rw [mul_atom]; rfl

lemma QP (e : i+1+j=n+1) (r s : ℕ) (x : B.obj i) (y : B.obj j) :
    mul B e (Q B r x) (P B s y) =
      Q B (r+s+1) (B.mul i j n (by omega) x y) := by
  obtain rfl : n = i+j := by omega
  rw [mul_atom]; rfl

lemma QQ (e : i+1+(j+1)=n) (r s : ℕ) (x : B.obj i) (y : B.obj j) :
    mul B e (Q B r x) (Q B s y) = 0 := by
  rw [mul_atom]; rfl

end Monodromy.PL.Cylinder

