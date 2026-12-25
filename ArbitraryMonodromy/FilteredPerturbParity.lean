module

public import ArbitraryMonodromy.FilteredPerturbEuler
public import ArbitraryMonodromy.PureEuler

@[expose] public section

/-! When internal weights are even, the same-index term is forced
to vanish. Thus a perturbation may be specified merely by its component
lowering exterior index by one and the filtration bound. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

namespace Perturbation
variable (P : Perturbation w F) {m : ℤ}

variable (H : Weights w F)

def ofEven (H : Weights w F)
    (D : ∀ n : ℤ, columns w F n →ₗ[k] columns w F (n+1))
    (sq : ∀ n x, D (n+1) (D n x) = 0)
    (lead : ∀ n (i : ℕ) (x : columns w F n), (∀ j ≤ i, x j = 0) →
      (D n x i).val = d F (x (i+1)).val) : Perturbation w F where
  D := D
  square := sq
  leading n i x hx := by
    rcases Int.even_or_odd (n+i) with he|ho
    · have h₁ : Odd (n+1+i) := by rw [Int.odd_iff]; rw [Int.even_iff] at he; omega
      have h₂ : Odd (n+↑(i+1)) := by rw [Int.odd_iff]; rw [Int.even_iff] at he; omega
      have a : (D n x i).val = 0 := (odd_part H.even H.parity h₁).le (D n x i).property
      have b : (x (i+1)).val = 0 := (odd_part H.even H.parity h₂).le (x (i+1)).property
      rw [a,b,map_zero]
    · apply lead
      intro j hj
      rcases hj.eq_or_lt with rfl|h
      · exact Subtype.ext ((odd_part H.even H.parity ho).le (x j).property)
      · exact hx j h

lemma part_low (hw : ∀ j, 0 < w j) (hf : ∀ f ∈ F, 0 < f.2)
    (lt : n < i) : part w F i n = ⊥ := by
  induction F generalizing i n with
  | nil =>
    by_cases hi : i = 0
    · subst i
      erw [part,ite_eq_left rfl]
      apply (Submodule.eq_bot_iff _).mpr
      intro x hx
      change IsWeightedHomogeneous w x n at hx
      have he := component_neg hw lt x
      rw [component,hx.weightedHomogeneousComponent_same] at he
      exact he
    · erw [part,ite_eq_right hi]
  | cons f F ih =>
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := part_pair.mp h
    have H : ∀ a ∈ F, 0 < a.2 := fun a ha => hf a (by simp [ha])
    have he := hf f (by simp)
    rw [ih H lt] at hx
    rw [ih H (by omega)] at hy
    exact Prod.ext hx hy

include H

lemma columns_negative (hn : n < 0) (x : columns w F n) : x = 0 := by
  funext j
  exact Subtype.ext ((part_low H.positive H.degrees
    (by omega : n+j < (j : ℤ))).le (x j).property)

theorem negative (hn : n < 0) : Subsingleton (P.Group n) := by
  have hs : Subsingleton (LinearMap.ker (P.D n)) :=
    ⟨fun x y => Subtype.ext ((columns_negative H hn x.val).trans
      (columns_negative H hn y.val).symm)⟩
  exact Function.Surjective.subsingleton (P.onto n)

theorem β_negative (hn : n < 0) : P.β n = 0 := by
  have := P.negative H hn
  exact finrank_zero_of_subsingleton

end Perturbation
end Monodromy.Pure
