module

public import ArbitraryMonodromy.ClosedTotal
public import ArbitraryMonodromy.Quadrics

@[expose] public section

/-! Homogeneous induction for the algebra of even polynomial generators. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

/-- Homogeneous induction with explicit weights on the products. -/
lemma polynomial_induction (w : ι → ℕ)
    (P : ∀ n : ℕ, ∀ p : S, IsWeightedHomogeneous w p n → Prop)
    (constant : ∀ r h, P 0 (C r) h)
    (variableCase : ∀ a h, P (w a) (X a) h)
    (zero : ∀ n h, P n 0 h)
    (add : ∀ n p q hp hq, P n p hp → P n q hq → P n (p+q) (hp.add hq))
    (mul : ∀ i j p q hp hq, P i p hp → P j q hq → P (i+j) (p*q) (hp.mul hq))
    {n : ℕ} (p : S) (hp : IsWeightedHomogeneous w p n) : P n p hp := by
  have powX (a : ι) (m : ℕ) :
      ∃ h, P (m • w a) (X a ^ m) h := by
    induction m with
    | zero =>
      rw [zero_smul,pow_zero]
      exact ⟨isWeightedHomogeneous_one ℚ w,constant 1 _⟩
    | succ m ih =>
      rw [succ_nsmul,pow_succ]
      obtain ⟨h,hp⟩ := ih
      have hx := isWeightedHomogeneous_X ℚ w a
      exact ⟨h.mul hx,mul _ _ _ _ _ _ hp (variableCase a hx)⟩
  refine IsWeightedHomogeneous.induction_on (motive := fun p hp => P n p hp)
    (zero n _) (add n) ?_ hp
  intro d r hd
  subst n
  clear hp
  suffices ∃ h, P (Finsupp.weight w d) (monomial d r) h by exact this.choose_spec
  induction d using Finsupp.induction with
  | zero =>
    rw [map_zero,monomial_zero']
    exact ⟨isWeightedHomogeneous_C _ _,constant r _⟩
  | single_add a m d _ _ ih =>
    rw [add_comm,monomial_add_single,map_add,Finsupp.weight_single]
    obtain ⟨ha,pa⟩ := powX a m
    obtain ⟨hd,pd⟩ := ih
    exact ⟨hd.mul ha,mul _ _ _ _ _ _ pd pa⟩

abbrev Poly (w : ι → ℕ) (n : ℕ) := (weightedHomogeneousSubmodule ℚ w n : Type)

def product (w : ι → ℕ) (e : i+j=n) : Poly w i →ₗ[ℚ] Poly w j →ₗ[ℚ] Poly w n :=
  LinearMap.mk₂ ℚ (fun x y => ⟨x.val * y.val,by subst n; exact
    (show IsWeightedHomogeneous w x.val i from x.property).mul y.property⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _))
    (fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _))

lemma parity (hw : ∀ a, Even (w a)) {p : S} (hp : IsWeightedHomogeneous w p n) :
    Even n ∨ p = 0 := by
  refine polynomial_induction w (fun n p _ => Even n ∨ p = 0)
    (fun _ _ => .inl Even.zero) (fun a _ => .inl (hw a)) (fun _ _ => .inr rfl) ?_ ?_ p hp
  · intro n p q _ _ a b
    rcases a with a | rfl
    · exact .inl a
    simpa using b
  · intro i j p q _ _ a b
    rcases a with a | rfl
    · rcases b with b | rfl
      · exact .inl (a.add b)
      · exact .inr (mul_zero _)
    · exact .inr (zero_mul _)

end Monodromy.PL.Closed

