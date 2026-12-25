module

public import ArbitraryMonodromy.FilteredClosedGenerators
public import ArbitraryMonodromy.SectionSixComparison

@[expose] public section

/-! The canonical minimal algebra of the four-dimensional example
has precisely two generators of degree two and two of degree three.
The comparison with the explicit two-quadric model is a degreewise
bijection of differential graded algebras. -/

noncomputable section
namespace Monodromy.PL.SectionSix
open Singular Singular.Fib Pell Closed
open Module
variable {Y : Type} [TopologicalSpace Y] (M : Model ℚ Y Cup) (h : M.grade = Cup.monodromy.grade)

lemma positive : ∀ a, 0 < w a := fun _ => by unfold w; decide

lemma no_terms_quadric (p : Poly w 4) (a : Bool) :
    p.val.coeff (Finsupp.single a 1) = 0 := by
  by_contra he
  have hw := term_weight p he
  rw [Finsupp.weight_single,one_smul] at hw
  change (2:ℕ) = 4 at hw
  contradiction

lemma tower_minimal : MinimalStage model := by
  have s := start_minimal even positive
  have hn : NoTerms equations := by
    intro p hp a
    simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact no_terms_quadric xy a
    · exact no_terms_quadric quad a
  exact tower.minimal positive hn s (presentation.no_closed (tower.constants s.reduced.degreeZero))

lemma tower_sizes : Sizes (free even) [3,3] model := by
  have s := start_minimal even positive
  have r := (DGA.single (n:=3) first).reduced s.reduced (by decide)
  have he : (DGA.single (n:=3) first).adjoin.unit ≠ 0 := by
    intro he
    apply s.unit
    apply (DGA.single (n:=3) first).incl_injective 0
    rw [DGA.Hom.map_unit,map_zero,he]
  exact .cons (n:=3) first (by decide) s.reduced s.unit
    (.cons (n:=3) second (by decide) r he (.nil _))

variable [SimplyConnectedSpace Y]

include h in
theorem canonical :
    ∃ c : model.Hom (minimalForms Y), (∀ n, Function.Bijective (c.map n)) ∧
      ∀ n (x : model.H n),
        M.embed n (minimalH Y n (c.mapH n (forward.mapH n x))) =
          Cup.monodromy.rep gen (M.embed n (minimalH Y n (c.mapH n x))) := by
  obtain ⟨b,hb,he⟩ := compatible M h
  obtain ⟨c,hc,he'⟩ := tower.canonical presentation b hb (rational_connected Y)
    tower_minimal.reduced tower_minimal.minimal
  refine ⟨c,hc,fun n x => ?_⟩
  change M.embed n (rational Y n ((DGA.Minimal.projection (rationalForms Y)).mapH n
      (c.mapH n (forward.mapH n x)))) =
    Cup.monodromy.rep gen (M.embed n (rational Y n
      ((DGA.Minimal.projection (rationalForms Y)).mapH n (c.mapH n x))))
  rw [he',he']
  exact he n x

include h in
theorem distribution : Distribution (rationalForms Y) w [3,3] := by
  obtain ⟨c,hc,_⟩ := canonical M h
  exact tower_sizes.distribution positive c hc

include h in
theorem dimensions :
    DGA.Minimal.Stops (rationalForms Y) 2 ∧
    finrank ℚ (DGA.Minimal.generators (rationalForms Y) 0).V = 2 ∧
    finrank ℚ (DGA.Minimal.generators (rationalForms Y) 1).V = 2 ∧
    ∀ i, FiniteDimensional ℚ (DGA.Minimal.generators (rationalForms Y) i).V := by
  have d := distribution M h
  refine ⟨?_,?_,?_,fun i => (d i).1⟩
  · apply (DGA.Minimal.stops_iff _).mpr
    intro i hi
    have := (d i).1
    apply (finrank_zero_iff (R:=ℚ)).mp
    rw [(d i).2,multiplicity_above]
    exact lt_of_le_of_lt (show max (Finset.univ.sup w) ([3,3].toFinset.sup id) ≤ 3 by
      decide) (by omega)
  · rw [(d 0).2,Closed.multiplicity,Nat.card_eq_fintype_card]
    decide
  · rw [(d 1).2,Closed.multiplicity,Nat.card_eq_fintype_card]
    decide

end Monodromy.PL.SectionSix
