module

public import ArbitraryMonodromy.Transfer
public import ArbitraryMonodromy.CharacteristicZero

@[expose] public section

/-!
Choose compatible homogeneous bases in almost all reductions. Their
multiplication tables come by specializing the original structure constants.
-/

noncomputable section
namespace Monodromy.Hilbert
open MvPolynomial Module Transfer
variable {ι k β : Type*} [Field k] [Fintype β]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {b : β → MvPolynomial ι k} {δ : β → ℤ}

lemma independent (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤)
    (size : ∀ d, dim w I d = Fintype.card {i // δ i = d}) :
    LinearIndependent k (family I b) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let d := δ j
  have li : LinearIndependent k (slice I b δ d) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change _ = finrank k (Submodule.span _ _)
    rw [← graded_span gr hb sp]
    exact (size _).symm
  have hmem : (∑ i, c i • b i) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k I _ = _
    simp only [map_sum, map_smul]
    exact hc
  have H := gr hmem d
  rw [map_sum, ← Fintype.sum_subtype_add_sum_subtype (fun i => δ i = d)] at H
  have hz : (∑ i : {i // ¬ δ i = d}, component w d (c i.val • b i.val)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, component, (hb i.val).weightedHomogeneousComponent_ne _ (Ne.symm i.property),
      smul_zero]
  have he (i : {i // δ i = d}) :
      component w d (c i.val • b i.val) = c i.val • b i.val := by
    have hh : IsWeightedHomogeneous w (b i.val) d := by simpa only [i.property] using hb i.val
    rw [map_smul, component, hh.weightedHomogeneousComponent_same]
  simp only [hz, add_zero, he] at H
  apply Fintype.linearIndependent_iff.mp li (fun i => c i.val) _ ⟨j, rfl⟩
  have e : Ideal.Quotient.mkₐ k I (∑ i : {i // δ i = d}, c i.val • b i.val) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr H
  simp only [map_sum, map_smul] at e
  exact e

lemma adapted_basis (gr : GradedIdeal w I)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family I b)) = ⊤)
    (li : LinearIndependent k (family I b)) :
    ∃ B : Basis β k (S ⧸ I), ⇑B = family I b ∧ Adapted B δ (piece w I) := by
  refine ⟨Basis.mk li sp.ge, Basis.coe_mk _ _, ?_⟩
  intro d
  simp only [Basis.mk_apply]
  exact graded_span gr hb sp d

end Monodromy.Hilbert

namespace Monodromy.Spread
open MvPolynomial Module Transfer Hilbert Filter
universe u v z
variable {ι : Type u} [Fintype ι] {k : Type v} [Field k] {β : Type z} [Fintype β]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {F : List (MvPolynomial ι k)} {b : β → MvPolynomial ι k} {δ : β → ℤ}

abbrev idealAt (F : List S) (t : Finset k) := Ideal.ofList (F.map (pol t))
abbrev fibre (F : List S) (t : Finset k) := MvPolynomial ι (K t) ⧸ idealAt F t

def Good (w : ι → ℤ) (F : List S) (b : β → S) (δ : β → ℤ) (s : ℤ) (t : Finset k) : Prop :=
  (∃ B : Basis β (K t) (fibre F t), ⇑B = family (idealAt F t) (pol t ∘ b) ∧
    Adapted B δ (piece w (idealAt F t))) ∧ Nonempty (Splitting (piece w (idealAt F t)) s)

theorem models [CharZero k] [FiniteDimensional k (S ⧸ Ideal.ofList F)]
    (P : Presentation w (Ideal.ofList F) F) (square : F.length = Fintype.card ι)
    (rows : RowsInFiniteFields.{u,v} w F.length) {s : ℤ} (hs : 0 < s)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family (Ideal.ofList F) b)) = ⊤)
    (li : LinearIndependent k (family (Ideal.ofList F) b)) :
    ∀ᶠ t : Finset k in atTop, Good w F b δ s t := by
  have hn : (1 : S) ∉ Ideal.ofList F := fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h)
  filter_upwards [specialize P (isWeightedHomogeneous_one k w) hn, spanning (b := b) sp,
    large (k := k) (finrank k (S ⧸ Ideal.ofList F))] with t data st big
  obtain ⟨P', _, fin, bound, eq⟩ := data
  have hbt : ∀ i, IsWeightedHomogeneous w ((pol t ∘ b) i) (δ i) :=
    fun i => homogeneous (hb i) t
  have card := grade_card P.graded hb sp li
  have lit := independent P'.graded hbt st (fun d => (eq d).trans (card d))
  refine ⟨adapted_basis P'.graded hbt st lit, ?_⟩
  have dim := bound.trans_lt big
  apply finite_splitting (prime t) dim P' (by simp [square]) _ hs
  intro f len Pf
  have eid := Pf.ideal
  have e : idealAt F t = Ideal.ofList f := eid.symm
  have Pf' : Presentation w (Ideal.ofList f) f := e ▸ Pf
  apply rows (K t) (prime t) f (by simpa using len) Pf'
  · rw [eid]; exact fin
  · rw [eid]; exact dim

end Monodromy.Spread
