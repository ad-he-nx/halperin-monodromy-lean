module

public import ArbitraryMonodromy.SingularTransport

@[expose] public section

/-! A commutative algebra presentation of the actual total cohomology.
No action of the fundamental group, and no choice of product on the
cohomology groups, is included in this hypothesis. -/

noncomputable section
namespace Monodromy.Singular.Fib
open scoped DirectSum
universe u v w z
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y]
    {Z : Type z} [TopologicalSpace Z] {A : Type u} [CommRing A] [Algebra k A]

abbrev Total (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :=
  ⨁ n : ℕ, H k Y n

abbrev single (n : ℕ) : H k Y n →ₗ[k] Total k Y :=
  DirectSum.lof k ℕ (H k Y) n

def onTotal (e : ∀ n : ℕ, H k Y n ≃ₗ[k] H k Z n) : Total k Y ≃ₗ[k] Total k Z :=
  DirectSum.congrLinearEquiv e

lemma onTotal_single (e : ∀ n : ℕ, H k Y n ≃ₗ[k] H k Z n) (n : ℕ) (x : H k Y n) :
    onTotal e (single n x) = single n (e n x) :=
  DirectSum.lmap_lof (fun i => (e i).toLinearMap) n x

structure Model (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y]
    (A : Type u) [CommRing A] [Algebra k A] where
  equiv : Total k Y ≃ₗ[k] A
  cup : ∀ {i j : ℕ} (x : H k Y i) (y : H k Y j),
    equiv (single (i+j) (cupH x y)) = equiv (single i x) * equiv (single j y)

namespace Model
variable (M : Model k Y A)

def embed (n : ℕ) : H k Y n →ₗ[k] A :=
  M.equiv.toLinearMap.comp (single n)

lemma embed_injective (n : ℕ) : Function.Injective (M.embed n) :=
  M.equiv.injective.comp (DirectSum.of_injective n)

lemma embed_cup {i j : ℕ} (x : H k Y i) (y : H k Y j) :
    M.embed (i+j) (cupH x y) = M.embed i x * M.embed j y := M.cup x y

def grade : ℤ → Submodule k A
  | .ofNat n => (M.embed n).range
  | .negSucc _ => ⊥

def degree (n : ℕ) : H k Y n ≃ₗ[k] M.grade n :=
  LinearEquiv.ofInjective _ (M.embed_injective n)

lemma degree_val (n : ℕ) (x : H k Y n) : (M.degree n x).val = M.embed n x := rfl

lemma induction (P : A → Prop) (zero : P 0) (of : ∀ (i : ℕ) (x : H k Y i), P (M.embed i x))
    (add : ∀ x y, P x → P y → P (x+y)) : ∀ x, P x := by
  intro x
  obtain ⟨x,rfl⟩ := M.equiv.surjective x
  induction x using DirectSum.induction_on with
  | zero => rwa [map_zero]
  | of i x => exact of i x
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

def pull (e : ∀ n : ℕ, H k Z n ≃ₗ[k] H k Y n)
    (mul : ∀ {i j : ℕ} (x : H k Z i) (y : H k Z j),
      e (i+j) (cupH x y) = cupH (e i x) (e j y)) : Model k Z A where
  equiv := (onTotal e).trans M.equiv
  cup x y := by
    simp only [LinearEquiv.trans_apply,onTotal_single,mul,M.cup]

end Model

abbrev Bundle {E : Type w} [TopologicalSpace E] {X : Type v} [TopologicalSpace X]
    (π : C(E,X)) (k : Type u) [Field k] (A : FundamentalGroupoid X → Type u)
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] :=
  ∀ x : FundamentalGroupoid X, Model k (fibre π x.as) (A x)

end Monodromy.Singular.Fib
