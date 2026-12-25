module

public import ArbitraryMonodromy.Divisibility
public import ArbitraryMonodromy.CharacteristicZero

@[expose] public section

/-! Lemma 4 of the manuscript. A simultaneous Frobenius power for all
prefixes, obtained from a presentation and the strict dimension bound.
No valuation, gradient, or divisibility hypothesis is needed. -/

namespace Monodromy
open Module Parameters MvPolynomial
universe u
variable {ι k : Type u} [Field k] [Fintype ι]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}
    [FiniteDimensional k (MvPolynomial ι k ⧸ I)] {p : ℕ} [CharP k p] [hp : Fact p.Prime]

theorem Presentation.local_rows (P : Presentation w I F) (dim : finrank k (S ⧸ I) < p) :
    HasLocalRows w F p := by
  obtain ⟨G, init, term, test, gen⟩ := P.tests
  obtain ⟨β, _, v, card, free⟩ := prefixes P
  refine ⟨G,init,term,test,?_⟩
  intro l h r e
  obtain ⟨R,_,_,s,B,A⟩ := free l h r e
  obtain ⟨T,_,⟨g⟩⟩ := A.free.generic
  have proper : Ideal.ofList l ≠ ⊤ := by
    intro ht
    apply P.proper
    rw [← P.ideal, e, Ideal.ofList_append, ht, top_sup_eq]
  have : Nontrivial T := g.nontrivial proper
  have : CharP T p := CharP.of_ringHom_of_ne_zero (g.ψ.comp C) p hp.out.ne_zero
  refine ⟨T,_,_,_,inferInstance,g.chart B.free,(gen _).1,?_⟩
  intro b hb
  apply g.relation A B (card.trans_lt dim) (gen l).1 (gen l).2
  rw [← append_eq_cut, ← (gen _).2]
  exact Ideal.subset_span hb

theorem Presentation.lemma_four (P : Presentation w I F) (dim : finrank k (S ⧸ I) < p) :
    ∃ G n, Setup w F (wt w) G ∧ BranchFamily F G (p ^ (n : ℕ)) :=
  P.setup (P.local_rows dim) hp.out.one_lt

theorem branch_input (w : ι → ℤ) (len : ℕ) (dim : finrank k (S ⧸ I) < p) :
    BranchInput w I len p :=
  fun _ _ P => P.local_rows dim

theorem rows_in_finite_fields (w : ι → ℤ) (len : ℕ) : RowsInFiniteFields.{u,u} w len :=
  fun _ _ _ _ _ _ _ _ P _ dim => P.local_rows dim

end Monodromy
