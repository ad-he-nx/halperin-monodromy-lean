module

public import ArbitraryMonodromy.SingularDGA
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Tactic.Module

@[expose] public section

/-! Rational polynomial paths on a graded algebra, scalar at the cone point. -/

noncomputable section
namespace Monodromy.PL.Cylinder
open scoped DirectSum
variable (B : DGA ℚ) {n i j l a b c : ℕ}

/-- The nonconstant monomials are t^(r+1) x and t^r dt x, respectively.
The scalar tag is independent of the unit of B, even when B is zero. -/
inductive Tag : ℕ → Type where
  | scalar : Tag 0
  | term {n : ℕ} (r : ℕ) : Tag n
  | form {n : ℕ} (r : ℕ) : Tag (n+1)
deriving DecidableEq

abbrev coeff : {n : ℕ} → Tag n → ModuleCat ℚ
  | _, .scalar => ModuleCat.of ℚ ℚ
  | n, .term _ => B.obj n
  | n+1, .form _ => B.obj n

abbrev Space (n : ℕ) := ⨁ s : Tag n, (coeff B s : Type)

abbrev put (s : Tag n) : coeff B s →ₗ[ℚ] Space B n :=
  DirectSum.lof ℚ _ (fun s => coeff B s) s
abbrev C : ℚ →ₗ[ℚ] Space B 0 := put B .scalar
abbrev P (r : ℕ) : B.obj n →ₗ[ℚ] Space B n := put B (n := n) (.term r)
abbrev Q (r : ℕ) : B.obj n →ₗ[ℚ] Space B (n+1) := put B (n := n+1) (.form r)

section
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def lift (f : ∀ s : Tag n, coeff B s →ₗ[ℚ] M) : Space B n →ₗ[ℚ] M :=
  DirectSum.toModule ℚ _ _ f

@[simp] lemma lift_put (f : ∀ s : Tag n, coeff B s →ₗ[ℚ] M) (s) (x) :
    lift B f (put B s x) = f s x := DirectSum.toModule_lof ℚ (M := fun t => (coeff B t : Type)) (φ := f) s x

def bilinear (f : ∀ (s : Tag i) (t : Tag j), coeff B s →ₗ[ℚ] coeff B t →ₗ[ℚ] M) :
    Space B i →ₗ[ℚ] Space B j →ₗ[ℚ] M :=
  lift B fun s => (lift B fun t => (f s t).flip).flip

lemma bilinear_put (f : ∀ (s : Tag i) (t : Tag j), coeff B s →ₗ[ℚ] coeff B t →ₗ[ℚ] M)
    (s t) (x y) : bilinear B f (put B s x) (put B t y) = f s t x y := by
  rw [bilinear,lift_put,LinearMap.flip_apply,lift_put,LinearMap.flip_apply]

end

lemma induction (x : Space B n) {motive : Space B n → Prop} (zero : motive 0)
    (atom : ∀ s : Tag n, ∀ x, motive (put B s x))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  DirectSum.induction_on x zero atom add

def atomD : ∀ {i} (s : Tag i), coeff B s →ₗ[ℚ] Space B (i+1)
  | _,.scalar => 0
  | i,.term r => (P B r).comp (B.d i) + ((r:ℚ)+1) • Q B r
  | i+1,.form r => -((Q B r).comp (B.d i))

def d (i : ℕ) : Space B i →ₗ[ℚ] Space B (i+1) := lift B (atomD B)

lemma d_C (r : ℚ) : d B 0 (C B r) = 0 := lift_put B (atomD B) .scalar r
lemma d_P (r : ℕ) (x : B.obj n) :
    d B n (P B r x) = P B r (B.d n x) + ((r:ℚ)+1) • Q B r x := lift_put B (n := n) (atomD B) (.term r) x
lemma d_Q (r : ℕ) (x : B.obj n) :
    d B (n+1) (Q B r x) = -Q B r (B.d n x) := lift_put B (n := n+1) (atomD B) (.form r) x

lemma dd (n) (x : Space B n) : d B (n+1) (d B n x) = 0 := by
  induction x using induction B with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | atom s x =>
    cases s with
    | scalar => rw [d_C,map_zero]
    | term r => rw [d_P,map_add,d_P,map_smul,d_Q,B.dd,map_zero,zero_add,smul_neg,add_neg_cancel]
    | form r => rw [d_Q,map_neg,d_Q,B.dd,map_zero,neg_zero,neg_zero]

end Monodromy.PL.Cylinder

