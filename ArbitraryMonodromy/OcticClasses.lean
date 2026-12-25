module

public import ArbitraryMonodromy.PellClasses
public import ArbitraryMonodromy.OcticTrace
public import ArbitraryMonodromy.SingularOcticInvariant
public import ArbitraryMonodromy.FilteredTorusNeg

@[expose] public section

/-! Descent to the quotient preserves the cup products and intertwines the Pell action. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

def a : H ℚ X 2 := ((mem A).mpr rotA).choose
def b : H ℚ X 2 := ((mem B).mpr rotB).choose
def t : H ℚ X 4 := cupH a a

lemma read_a : mapH ℚ q 2 a = A := ((mem A).mpr rotA).choose_spec
lemma read_b : mapH ℚ q 2 b = B := ((mem B).mpr rotB).choose_spec
lemma read_t : mapH ℚ q 4 t = W := by
  exact (mapH_cup q a a).trans (by rw [read_a,AA])

lemma image_a : mapH ℚ pell.toContinuousMap 2 a = (3:ℚ) • a + (2:ℚ) • b := by
  apply inj 2
  rw [restrict_unit,map_add,map_smul,map_smul,read_a,read_b]
  exact unitA

lemma image_b : mapH ℚ pell.toContinuousMap 2 b = (4:ℚ) • a + (3:ℚ) • b := by
  apply inj 2
  rw [restrict_unit,map_add,map_smul,map_smul,read_a,read_b]
  exact unitB

lemma form (hw : W ≠ 0) : Cup.Table (single 2 a) (single 2 b) (single 4 t) := by
  have ab : cupH a b = 0 := by
    apply inj 4
    exact (mapH_cup q a b).trans (by rw [read_a,read_b,AB,map_zero])
  have ba : cupH b a = 0 := by
    apply inj 4
    exact (mapH_cup q b a).trans (by rw [read_b,read_a,BA,map_zero])
  have bb : cupH b b = (-2:ℚ) • t := by
    apply inj 4
    exact (mapH_cup q b b).trans (by rw [read_b,BB,map_smul,read_t])
  refine ⟨single_mul a a,?_,?_,?_,?_⟩
  · rw [single_mul,ab,map_zero]
  · rw [single_mul,ba,map_zero]
  · rw [single_mul,bb,map_smul]
  · intro h
    have hz : t = 0 := DirectSum.of_injective _ (β := H ℚ X) (h.trans (map_zero _).symm)
    exact hw (by rw [← read_t,hz,map_zero])

lemma middle_spans
    (hs : ∀ z : H ℚ T 2, z ∈ Submodule.span ℚ {v | ∃ i j : Fin 4, i < j ∧ pair i j = v})
    (z : H ℚ X 2) : ∃ v : Pell.V, z = v.1 • a + v.2 • b := by
  have he := (mem (mapH ℚ q 2 z)).mp ⟨z,rfl⟩
  obtain ⟨v,hv⟩ := fixed_span hs he
  refine ⟨v,inj 2 ?_⟩
  rw [map_add,map_smul,map_smul,read_a,read_b]
  exact hv

lemma top_spans (hw : W ≠ 0) (z : H ℚ X 4) : ∃ c : ℚ, z = c • t := by
  have := Torus.finite ℚ 4 4
  have he : Module.finrank ℚ (H ℚ T 4) = 1 :=
    (Torus.finrank ℚ 4 4).trans (Nat.choose_self _)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' W hw).mp he (mapH ℚ q 4 z)
  refine ⟨c,inj 4 ?_⟩
  rw [map_smul,read_t]
  exact hc.symm

end Monodromy.Singular.Octic.Forms

