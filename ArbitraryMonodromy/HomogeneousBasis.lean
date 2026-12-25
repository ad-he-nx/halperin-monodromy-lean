module

public import ArbitraryMonodromy.Hilbert
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
A homogeneous spanning family restricts in each degree. A nonzero
homogeneous class can be distinguished in a homogeneous basis. This
will let us retain nonmembership in the ideal without choosing minors.
-/

noncomputable section
namespace Monodromy.Hilbert
open MvPolynomial Module
universe u v
variable {ι : Type u} {k : Type v} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {d : ℤ}

def family (I : Ideal S) {β : Type*} (b : β → S) : β → S ⧸ I :=
  fun i => Ideal.Quotient.mk I (b i)

lemma basis_through [FiniteDimensional k (S ⧸ I)] {x : S}
    (spanAll : ⨆ j, piece w I j = ⊤) (hx : IsWeightedHomogeneous w x d) (hn : x ∉ I) :
    ∃ (β : Type (max u v)) (_ : Fintype β) (b : β → S) (δ : β → ℤ),
      (∀ j, IsWeightedHomogeneous w (b j) (δ j)) ∧
      Submodule.span k (Set.range (family I b)) = ⊤ ∧ LinearIndependent k (family I b) ∧
      ∃ j, family I b j = Ideal.Quotient.mk I x := by
  let y := Ideal.Quotient.mk I x
  let t : Set (S ⧸ I) := {z | ∃ d, z ∈ piece w I d}
  have ht : ⊤ ≤ Submodule.span k t := by
    rw [← spanAll]
    exact iSup_le fun i _ hz => Submodule.subset_span ⟨i, hz⟩
  have hs : LinearIndepOn k id {y} :=
    by rw [linearIndepOn_singleton_iff]; exact fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mp he)
  have sub : {y} ⊆ t :=
    Set.singleton_subset_iff.mpr ⟨d, mem_piece.mpr ⟨x, hx, rfl⟩⟩
  let B := Basis.extendLe hs sub ht
  let β := ↥(hs.extend sub)
  have pick (i : β) : ∃ (d : ℤ) (f : S), IsWeightedHomogeneous w f d ∧
      Ideal.Quotient.mk I f = B i := by
    obtain ⟨d, hd⟩ := Basis.extendLe_subset hs sub ht (show B i ∈ Set.range B from ⟨i, rfl⟩)
    exact ⟨d, mem_piece.mp hd⟩
  choose δ b hb he using pick
  have H : family I b = B := funext he
  refine ⟨β, FiniteDimensional.fintypeBasisIndex B, b, δ, hb, ?_⟩
  rw [H]
  exact ⟨B.span_eq, B.linearIndependent, Basis.subset_extendLe hs sub ht (Set.mem_singleton y)⟩

variable {β : Type*} [Fintype β] {b : β → MvPolynomial ι k} {δ : β → ℤ}

def slice (I : Ideal S) (b : β → S) (δ : β → ℤ) (d : ℤ) : {i // δ i = d} → S ⧸ I :=
  family I b ∘ Subtype.val

lemma graded_span (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤) (d : ℤ) :
    piece w I d = Submodule.span k (Set.range (slice I b δ d)) := by
  classical
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.mp hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (show Ideal.Quotient.mk I f ∈ Submodule.span k (Set.range (family I b)) by rw [sp]; trivial)
    have hmem : (∑ i, c i • b i) - f ∈ I := by
      apply Ideal.Quotient.eq.mp
      change Ideal.Quotient.mkₐ k I _ = _
      simp only [map_sum, map_smul]
      exact hc
    have H := gr hmem d
    rw [map_sub, map_sum, component, hf.weightedHomogeneousComponent_same] at H
    rw [← Ideal.Quotient.eq.mpr H, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    by_cases e : δ i = d
    · have hbi : IsWeightedHomogeneous w (b i) d := e ▸ hb i
      rw [hbi.weightedHomogeneousComponent_same]
      change Ideal.Quotient.mkₐ k I (c i • b i) ∈ _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, e⟩, rfl⟩)
    · rw [(hb i).weightedHomogeneousComponent_ne _ (Ne.symm e), smul_zero, map_zero]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact mem_piece.mpr ⟨b i, hi ▸ hb i, rfl⟩

lemma grade_card (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤)
    (li : LinearIndependent k (family I b)) (d : ℤ) :
    dim w I d = Fintype.card {i // δ i = d} := by
  rw [dim, graded_span gr hb sp]
  exact finrank_span_eq_card (li.comp _ Subtype.val_injective)

lemma grade_bound (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤) (d : ℤ) :
    dim w I d ≤ Fintype.card {i // δ i = d} := by
  rw [dim, graded_span gr hb sp]
  exact finrank_range_le_card _

lemma nonzero_of_grade_card (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤)
    (size : ∀ d, dim w I d = Fintype.card {i // δ i = d}) (j : β) : family I b j ≠ 0 := by
  have li : LinearIndependent k (slice I b δ (δ j)) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change _ = finrank k (Submodule.span _ _)
    rw [← graded_span gr hb sp]
    exact (size _).symm
  exact li.ne_zero ⟨j, rfl⟩

end Monodromy.Hilbert
