module

public import ArbitraryMonodromy.FilteredDiagram

@[expose] public section

/-! Inductive assembly over simplex dimensions, and linear extension
from prescribed compatible data on proper faces. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]

section Assemble
variable {T : ℕ → Type} (P : ∀ p, T p → Prop) (R : ∀ p q, T p → T q → Prop)

def Step : Prop :=
  ∀ p (f : ∀ q, q < p → T q), (∀ q hq, P q (f q hq)) →
    (∀ q hq r (hr : r < q), R q r (f q hq) (f r (lt_trans hr hq))) →
    ∃ x, P p x ∧ ∀ q hq, R p q x (f q hq)

variable [∀ p, Inhabited (T p)] (h : Step P R)

def stage (h : Step P R) (p : ℕ) : T p := by
  classical
  exact Nat.strongRecOn p fun p f =>
    if h₁ : ∀ q hq, P q (f q hq) then
      if h₂ : ∀ q hq r (hr : r < q), R q r (f q hq) (f r (lt_trans hr hq)) then
        (h p f h₁ h₂).choose
      else default
    else default

lemma stage_ok (p : ℕ) :
    P p (stage P R h p) ∧ ∀ q, q < p → R p q (stage P R h p) (stage P R h q) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    let f := fun q (_ : q < p) => stage P R h q
    have h₁ : ∀ q hq, P q (f q hq) := fun q hq => (ih q hq).1
    have h₂ : ∀ q hq r (hr : r < q), R q r (f q hq) (f r (lt_trans hr hq)) :=
      fun q hq r hr => (ih q hq).2 r hr
    have e : stage P R h p = (h p f h₁ h₂).choose := by
      unfold stage
      rw [Nat.strongRecOn_eq]
      dsimp only
      split
      · split
        · rfl
        · rename_i hne
          exact (hne h₂).elim
      · rename_i hne
        exact (hne h₁).elim
    rw [e]
    exact (h p f h₁ h₂).choose_spec

end Assemble

namespace Diagram
variable {A B : Diagram k} {p q r n i j : ℕ}

lemma face_le (f : Face q p) : q ≤ p := by
  have he := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at he
  omega

lemma face_self (f : Face p p) : f = OrderEmbedding.id _ := by
  have h (x) : x ≤ f x := f.strictMono.id_le x
  have hs : Function.Surjective f := Finite.surjective_of_injective f.injective
  apply RelEmbedding.ext
  intro x
  induction x using Fin.induction with
  | zero =>
    obtain ⟨y,hy⟩ := hs 0
    exact (f.monotone (Fin.zero_le y)).trans_eq hy |>.antisymm (Fin.zero_le _)
  | succ x ih =>
    obtain ⟨y,hy⟩ := hs x.succ
    have h₁ : y ≤ x.succ := (h y).trans_eq hy
    have h₂ : x.castSucc < y := f.strictMono.lt_iff_lt.mp (by
      rw [hy,ih]; exact Fin.castSucc_lt_succ)
    have he : y = x.succ := h₁.antisymm (show x.val + 1 ≤ y.val from h₂)
    subst y
    exact hy

lemma linear_extension (h : Extend B) {V : Type} [AddCommGroup V] [Module k V]
    (p n : ℕ) (b : ∀ q, q < p → Face q p → V →ₗ[k] B.obj q n)
    (match' : ∀ q hq f r (hr : r < q) (g : Face r q) x,
      B.res g n (b q hq f x) = b r (lt_trans hr hq) (g.trans f) x) :
    ∃ T : V →ₗ[k] B.obj p n, ∀ q hq f x, B.res f n (T x) = b q hq f x := by
  let e := Module.Free.chooseBasis k V
  choose t ht using fun a => h p n (fun q hq f => b q hq f (e a))
    (fun q hq f r hr g => match' q hq f r hr g _)
  refine ⟨e.constr k t,fun q hq f x => ?_⟩
  have he : (B.res f n).comp (e.constr k t) = b q hq f := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,ht]
  exact DFunLike.congr_fun he x

end Diagram
end Monodromy.PL
