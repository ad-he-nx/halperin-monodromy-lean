module

public import ArbitraryMonodromy.Commutation

@[expose] public section

/-! Simultaneous eigenvectors can be taken homogeneous. -/

noncomputable section
namespace Monodromy.Torus
open Module Module.End Transfer
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {D T : End k A}

lemma project_commutes (H : WeightedCI V) (q : Projectors (action V))
    (hD : D ∈ tangent V) (d : ℤ) (x : A) : q.proj d (D x) = D (q.proj d x) := by
  obtain ⟨β,_,b,δ,ad⟩ := H.adapted
  have he : (q.proj d).comp D = D.comp (q.proj d) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, q.on_grade _ _ _ (hD.1 _ _ (ad.self i)),
      q.on_grade _ _ _ (ad.self i)]
    split <;> simp
  exact DFunLike.congr_fun he x

variable [CharZero k] [IsAlgClosed k]

theorem eigenbasis (H : WeightedCI V) :
    ∃ (ι : Type v) (_ : Fintype ι) (b : Basis ι k A) (δ : ι → ℤ),
      Adapted b δ V ∧ ∀ i, b i ∈ common V := by
  classical
  have := H.finite
  obtain ⟨q⟩ := (action V).projectors H
  let s := {x : A | x ∈ common V ∧ ∃ d, x ∈ V d}
  have hs : ⊤ ≤ Submodule.span k s := by
    rw [← spanning H]
    apply Submodule.span_le.mpr
    intro x hx
    rw [← q.sum x]
    apply Submodule.sum_mem
    intro i _
    refine Submodule.subset_span ⟨?_,i,q.mem i x⟩
    intro D hD
    obtain ⟨a,ha⟩ := hx D hD
    exact ⟨a,by rw [← project_commutes H q hD,ha,map_smul]⟩
  let b := Basis.ofSpan hs
  have := Module.Finite.finite_basis b
  let ft := Fintype.ofFinite (↑((linearIndepOn_empty k id).extend (Set.empty_subset s)))
  have hb (i) : b i ∈ s := Basis.ofSpan_subset hs (Set.mem_range_self i)
  choose δ deg using fun i => (hb i).2
  refine ⟨_,ft,b,δ,?_,fun i => (hb i).1⟩
  intro d
  apply le_antisymm
  · intro x hx
    have eq : q.proj d x = x := by rw [q.on_grade _ _ _ hx,ite_eq_left rfl]
    rw [← eq, ← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,q.on_grade _ _ _ (deg i)]
    apply Submodule.smul_mem
    split
    · rename_i h
      exact Submodule.subset_span ⟨⟨i,h⟩, rfl⟩
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    have hi := deg i.val
    rw [i.property] at hi
    exact hi

end Monodromy.Torus
