module

public import ArbitraryMonodromy.Presentation
public import ArbitraryMonodromy.WeightSplitting

@[expose] public section

/-! Intermediate reductions with the geometric, duality and coefficient
inputs made explicit. SerreTheorems assembles the topological results. -/

namespace Monodromy
open CategoryTheory MvPolynomial Module
universe u v w z

variable {k : Type u} [Field k] {C : Type v} {G : Type z} [Group G]
    {E : Pages.Family.{u,v,w} k C}

section Prime

variable {ι : Type*} [Fintype ι]
local notation "S" => MvPolynomial ι k
variable {wt : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

/-- Theorem 5 reduced to local branch rows, the Hilbert function from duality,
and the Serre coefficient package. The group may be taken to be the finite image.
No prime-to-p condition on its order is an input. -/
theorem prime_collapse (p : ℕ) [CharP k p] [hp : Fact p.Prime] [PerfectRing k p]
    [FiniteDimensional k (S ⧸ I)] (dim : finrank k (S ⧸ I) < p)
    (P : Presentation wt I F) (rows : BranchInput wt I F.length p)
    {m : ℤ} (top : finrank k (piece wt I m) = 1)
    (symm : ∀ i, finrank k (piece wt I i) = finrank k (piece wt I (m - i)))
    [Finite G] (act : GradedAction k G (S ⧸ I)) (faithful : Function.Injective act.rep)
    (gr : act.grade = piece wt I)
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E := by
  let : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr P.proper
  have du : Duality act.grade m := gr.symm ▸ P.duality top symm
  have hc : (Nat.card G : k) ≠ 0 := by
    apply order_unit p dim act du faithful
    intro D nil hD
    apply P.nilpotent p hp.out.one_lt rows nil
    unfold HasShift
    rw [← gr]
    exact hD
  apply collapse_of_vanishing act support pairs
  · intro s hs _ D hD
    apply P.negative p hp.out.one_lt (rows _ rfl P) hs
    unfold HasShift
    rw [← gr]
    exact hD
  · exact fun s _ _ => split_finite (act.data s).defect hc

end Prime

section Rational

variable {A : Type*} [CommRing A] [Algebra k A] [CharZero k]

/-- The infinitesimal obstruction in Corollary 3. -/
theorem no_unipotent (P : GradedAction k G A)
    (vanish : ∀ D : Derivation k A A, IsNilpotent D.toLinearMap →
      D.toLinearMap ∈ P.shifts 0 → D = 0)
    (g : G) (hg : IsNilpotent (P.rep g - 1)) : P.rep g = 1 := by
  by_contra hn
  obtain ⟨D, ne, nil, hs⟩ := Interpolation.unipotent_derivation (P.mul g) hg hn
  apply ne (vanish D nil _)
  intro i x hx
  rw [sub_zero]
  exact hs _ (P.stable g i) x hx

/-- Characteristic-zero collapse from a weight decomposition over the given
field and absence of negative derivations. There is no finiteness assumption on G. -/
theorem collapse_with_weights (P : GradedAction k G A)
    (vanish : ∀ s, 0 < s → Even s → ∀ D : Derivation k A A,
      D.toLinearMap ∈ P.shifts s → D = 0)
    (H : Subgroup G) [Finite (G ⧸ H)] (r t : ℤ → ℕ)
    (src : ∀ s, 0 < s → Even s → WeightBasis H (P.data s).E (Fin (r s)))
    (tgt : ∀ s, 0 < s → Even s → WeightBasis H (P.data s).B (Fin (t s)))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E P.data) :
    Pages.Collapse E := by
  apply collapse_of_vanishing P support pairs vanish
  intro s hs he inj
  exact split_weights (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (src s hs he)
    (tgt s hs he) _ inj

end Rational
end Monodromy
