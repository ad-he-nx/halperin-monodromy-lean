module

public import ArbitraryMonodromy.DescendIterate

@[expose] public section

/-! Excision for a two-set open cover. Every cocycle vanishing on
simplices subordinate to the cover admits a primitive with the same
support condition. Pointwise eventual stabilization, instead of a
uniform number of subdivisions, suffices because the boundary of each
simplex has finitely many faces. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems.SimplexData Subdivision Filter
universe u v

theorem small_exact {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {U V : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (cover : U ∪ V = Set.univ) {n : ℕ}
    (x : Simplex X (n+1) → k) (hx : ordinaryD (ModuleCat.of k k) X (n+1) x = 0)
    (sm : ∀ σ : Simplex X (n+1), Set.range σ ⊆ U ∨ Set.range σ ⊆ V → x σ = 0) :
    ∃ y : Simplex X n → k, ordinaryD (ModuleCat.of k k) X n y = x ∧
      ∀ σ : Simplex X n, Set.range σ ⊆ U ∨ Set.range σ ⊆ V → y σ = 0 := by
  choose y hy using cumulative_stable hu hv cover x sm
  refine ⟨y,?_,?_⟩
  · funext σ
    have he : ∀ᶠ i in atTop, Subdivision.d (cumulative x i) σ = Subdivision.d y σ := by
      have hf : ∀ᶠ i in atTop, ∀ j ∈ Finset.range (n+2),
          cumulative x i (σ.comp (onDelta (omitAt n j))) = y (σ.comp (onDelta (omitAt n j))) :=
        (eventually_all_finset _).mpr (fun j _ => hy _)
      filter_upwards [hf] with i hi
      rw [Subdivision.d,Subdivision.d,ordinaryD_apply,ordinaryD_apply]
      exact Finset.sum_congr rfl fun j hj => by rw [hi j hj]
    obtain ⟨i,hi,hz⟩ := (he.and (eventually_zero hu hv cover x sm σ)).exists
    rw [telescoping x hx,Pi.sub_apply,← realize_id (iterate x i) σ,hz,Pi.zero_apply,sub_zero] at hi
    exact hi.symm
  · intro σ hσ
    obtain ⟨i,hi⟩ := (hy σ).exists
    exact hi.symm.trans (cumulative_small x sm σ hσ i)

end Monodromy.Singular
