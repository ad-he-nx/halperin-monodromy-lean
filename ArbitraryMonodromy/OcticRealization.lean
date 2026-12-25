module

public import ArbitraryMonodromy.OcticClasses
public import ArbitraryMonodromy.FilteredTorus
public import ArbitraryMonodromy.SingularOcticSimple
public import ArbitraryMonodromy.SingularOcticVanish

@[expose] public section

/-! The complete rational graded cohomology and the Pell action of the torus quotient. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

lemma spans_two (z : H ℚ T 2) :
    z ∈ Submodule.span ℚ {v | ∃ i j : Fin 4, i < j ∧ pair i j = v} := by
  let E := Torus.basis ℚ 4 2
  have le : Submodule.span ℚ (Set.range E) ≤
      Submodule.span ℚ {v | ∃ i j : Fin 4, i < j ∧ pair i j = v} := by
    apply Submodule.span_mono
    rintro _ ⟨s,rfl⟩
    obtain ⟨i,j,h,he⟩ := Finset.card_eq_two.mp s.property
    rcases lt_or_gt_of_ne h with h|h
    · have eq : s = Torus.two i j h := Subtype.ext he
      rw [eq]
      exact ⟨i,j,h,(Torus.basis_2 ℚ i j h).symm⟩
    · have eq : s = Torus.two j i h := Subtype.ext (he.trans (Finset.pair_comm _ _))
      rw [eq]
      exact ⟨j,i,h,(Torus.basis_2 ℚ j i h).symm⟩
  rw [E.span_eq] at le
  exact le Submodule.mem_top

theorem top_ne : W ≠ 0 := smul_ne_zero (by norm_num : (4:ℚ) ≠ 0) (Torus.top ℚ)

theorem data : Cup.Classes a b t :=
  ⟨form top_ne,middle_spans spans_two,top_spans top_ne,Octic.vanish⟩

local instance : SimplyConnectedSpace X := Octic.simple

/-- A simply connected space with exactly the rational cohomology and
self-action from section 6 of the manuscript. -/
def realization : PellExample.Realization pell.toContinuousMap :=
  data.realization pell.toContinuousMap image_a image_b

end Monodromy.Singular.Octic.Forms

