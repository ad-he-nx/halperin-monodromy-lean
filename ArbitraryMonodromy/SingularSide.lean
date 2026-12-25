module

public import ArbitraryMonodromy.SingularSlide

@[expose] public section

/-! Side faces of the prism detected by vanishing barycentric coordinates. -/

noncomputable section
namespace Monodromy.Singular.Fib.Slide
open Convexity Semi LocalSystems.SimplexData
open scoped unitInterval
variable {n : ℕ}

lemma range_omit_iff (i : ℕ) (hi : i ≤ n+1) (j : Fin (n+2)) :
    j ∈ Set.range (omitAt n i) ↔ j.val ≠ i := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [omit_val]
    split <;> omega
  · intro h
    refine ⟨⟨if j.val < i then j.val else j.val-1,by split <;> omega⟩,?_⟩
    apply Fin.ext
    rw [omit_val]
    simp only
    split_ifs <;> omega

lemma range_δ_iff (i : Fin (n+2)) (x : Delta (n+1)) :
    x ∈ Set.range (δ n i.val) ↔ x.weights i = 0 := by
  change x ∈ Set.range (StdSimplex.map (omitAt n i.val)) ↔ _
  rw [StdSimplex.mem_range_map_iff]
  constructor
  · intro h
    exact h i (by rw [range_omit_iff _ (by omega)]; simp)
  · intro h j hj
    rw [range_omit_iff _ (by omega),not_not] at hj
    rwa [Fin.ext hj]

theorem on_side (i : ℕ) (hi : i ≤ n+1) (t : I) (x : Delta n) : boundary (t,δ n i x) :=
  Or.inr ⟨⟨i,by omega⟩,(range_δ_iff _ _).mp ⟨x,rfl⟩⟩

theorem boundary_cases (a : Box (n+1)) (ha : boundary a) :
    a.1 = 0 ∨ ∃ i ≤ n+1, ∃ x, a.2 = δ n i x := by
  rcases ha with h|⟨i,hi⟩
  · exact Or.inl h
  · obtain ⟨x,hx⟩ := (range_δ_iff i a.2).mpr hi
    exact Or.inr ⟨i.val,by omega,x,hx.symm⟩

end Monodromy.Singular.Fib.Slide
