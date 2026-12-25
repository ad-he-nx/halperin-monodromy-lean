module

public import ArbitraryMonodromy.Manuscript
public import ArbitraryMonodromy.IntrinsicSerre

@[expose] public section

/-! Theorem 1 and Theorem 5 with the natural second page, collapse,
and the restriction map. Use Conclusion.graded to identify the
associated graded pieces of the cohomology of the total space. -/

noncomputable section
namespace Monodromy.Manuscript
open Topology Set Singular Singular.Fib Singular.Hurewicz
open scoped DirectSum

variable {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    [T2Space B] [ConnectedSpace B] [CWComplex (univ : Set B)] {π : C(E,B)} (h : DiskLifting π)
    (b : B)

theorem theorem_one_full {A : Type} [CommRing A] [Algebra ℚ A] (M : Model ℚ (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) :
    h.Conclusion ℚ b := by
  have := connected_cw B
  exact h.conclusion b M ci even (.inl inferInstance)

/-- Positive Euler case with no algebra model among the inputs or in
the conclusion. The local systems have no finite rank hypothesis. -/
theorem theorem_one_positive_full [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ (fibre π b)))
    (pos : 0 < Pure.euler (Pure.numbers ℚ (fibre π b))) :
    h.Conclusion ℚ b := by
  have he := (PL.elliptic_total_iff y).mpr ⟨homotopy,cohomology⟩
  obtain ⟨A,_,_,M,ci,even⟩ := (PL.positive_characterization y).mpr ⟨he,pos⟩
  exact theorem_one_full h b M ci even

theorem theorem_five_full {k : Type} [Field k] [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    {A : Type} [CommRing A] [Algebra k A] (M : Model k (fibre π b) A)
    (ci : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) (size : Module.finrank k A < p) :
    h.Conclusion k b := by
  have := connected_cw B
  exact h.conclusion b M ci even (.inr ⟨p,hp.out,inferInstance,inferInstance,size⟩)

end Monodromy.Manuscript
