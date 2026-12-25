module

public import ArbitraryMonodromy.SingularSemi
public import ArbitraryMonodromy.SingularContract

@[expose] public section

/-! The Serre lifting hypothesis in relative simplex form. For a prism
over an (n+1)-simplex we prescribe a lift on the bottom and on its n+2
side faces. The prescribed maps on sides must agree on every common
codimension-two face and with the bottom map at time zero. Dimension
zero has no side faces. All parameter spaces in this definition are finite
simplices and their products with the unit interval. -/

noncomputable section
namespace Monodromy.Singular.Fib
open Semi
open scoped unitInterval
universe v w
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

def Matching : ∀ n : ℕ, (ℕ → C(I × Delta n,Y)) → Prop
  | 0, _ => True
  | n+1, B => ∀ i j : ℕ, i ≤ j → j ≤ n+1 → ∀ t x,
      B (j+1) (t,δ n i x) = B i (t,δ n j x)

structure SerreLifting (π : C(Y,X)) : Prop where
  point : ∀ (f : Simplex Y 0) (g : C(I × Delta 0,X)),
    (∀ x, π (f x) = g (0,x)) → ∃ F : C(I × Delta 0,Y),
      (∀ x, F (0,x) = f x) ∧ ∀ t x, π (F (t,x)) = g (t,x)
  fill : ∀ (n : ℕ) (f : Simplex Y (n+1)) (g : C(I × Delta (n+1),X))
      (B : ℕ → C(I × Delta n,Y)),
    (∀ x, π (f x) = g (0,x)) →
    (∀ i ≤ n+1, ∀ x, B i (0,x) = f (δ n i x)) →
    (∀ i ≤ n+1, ∀ t x, π (B i (t,x)) = g (t,δ n i x)) →
    Matching n B →
    ∃ F : C(I × Delta (n+1),Y), (∀ x, F (0,x) = f x) ∧
      (∀ t x, π (F (t,x)) = g (t,x)) ∧ ∀ i ≤ n+1, ∀ t x, F (t,δ n i x) = B i (t,x)

end Monodromy.Singular.Fib
