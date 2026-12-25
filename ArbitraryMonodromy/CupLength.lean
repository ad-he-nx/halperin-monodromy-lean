module

public import ArbitraryMonodromy.CupCover

@[expose] public section

/-! A finite contractible open cover bounds the cup powers of all positive-degree classes. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {T : Type z} [TopologicalSpace T] {n : ℕ}

namespace Fib
variable (x : H k X (n+1))

private theorem zero_on (s : Set X) [ContractibleSpace s] (f : C(Y,X)) :
    mapH k (Scalar.inc (f ⁻¹' s)) _ (mapH k f _ x) = 0 := by
  let g : C((f ⁻¹' s : Set Y),s) := ⟨fun a => ⟨f a.val,a.property⟩,
    (f.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  have he : f.comp (Scalar.inc (f ⁻¹' s)) = (Scalar.inc s).comp g := rfl
  have h := Contractible.positive (mapH k (Scalar.inc s) _ x)
  unfold mapH at *
  rw [← LinearMap.comp_apply,← induce_comp,he,induce_comp,LinearMap.comp_apply,h,map_zero]

/-- Restricting to the union of r contractible opens kills the r-th
power (one uses exponent one for the empty family). -/
theorem cover_power (c : Finset (Set X))
    (h : ∀ s ∈ c, IsOpen s ∧ ContractibleSpace s) :
    ∃ (j : ℕ) (y : H k X (j+1)),
      single (j+1) y = (single (n+1) x)^(max 1 c.card) ∧
      ∀ {Y : Type v} [TopologicalSpace Y] (f : C(Y,X)), Set.range f ⊆ ⋃₀ (c : Set (Set X)) →
        mapH k f _ y = 0 := by
  classical
  induction c using Finset.induction_on with
  | empty =>
    refine ⟨n,x,by simp,?_⟩
    intro Y _ f hh
    simp only [Finset.coe_empty,Set.sUnion_empty,Set.subset_empty_iff] at hh
    obtain ⟨z,hz⟩ := (D k Y).onto (n+1) (Scalar.L k Y) (mapH k f _ x)
    have hzero : z = 0 := by
      apply Subtype.ext
      funext a
      have hm : f (a (first _)) ∈ Set.range f := ⟨_,rfl⟩
      rw [hh] at hm
      exact False.elim hm
    rw [← hz,hzero,map_zero]
  | @insert s c hs ih =>
    obtain ⟨ho,hc⟩ := h s (Finset.mem_insert_self _ _)
    by_cases he : c = ∅
    · subst c
      refine ⟨n,x,by simp,?_⟩
      intro Y _ f hh
      simp only [Finset.coe_insert,Finset.coe_empty,Set.sUnion_insert,Set.sUnion_empty,Set.union_empty] at hh
      let g : C(Y,s) := ⟨fun a => ⟨f a,hh ⟨a,rfl⟩⟩,f.continuous.subtype_mk _⟩
      have hf : f = (Scalar.inc s).comp g := rfl
      have hv := Contractible.positive (mapH k (Scalar.inc s) _ x)
      unfold mapH at *
      rw [hf,induce_comp,LinearMap.comp_apply,hv,map_zero]
    have hc' (a) (ha : a ∈ c) := h a (Finset.mem_insert_of_mem ha)
    obtain ⟨j,y,hy,van⟩ := ih hc'
    refine ⟨j+1+n,cupH y x,?_,?_⟩
    · have hpos := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp he)
      change single (j+1+(n+1)) (cupH y x) = _
      rw [← single_mul y x,hy,Finset.card_insert_of_notMem hs,max_eq_right hpos,
        max_eq_right (by omega : 1 ≤ c.card+1),pow_succ]
    intro Y _ f hh
    let B : Set X := ⋃₀ (c : Set (Set X))
    have hb : IsOpen B := isOpen_sUnion fun a ha => (hc' a ha).1
    have hcov : f ⁻¹' B ∪ f ⁻¹' s = Set.univ := by
      rw [Finset.coe_insert,Set.sUnion_insert] at hh
      exact Set.eq_univ_of_forall fun a => (hh ⟨a,rfl⟩).symm
    change mapH k f (j+1+(n+1)) (cupH y x) = 0
    rw [mapH_cup]
    apply Scalar.cup_vanish (hb.preimage f.continuous) (ho.preimage f.continuous) hcov
    · unfold mapH
      rw [← LinearMap.comp_apply,← induce_comp]
      apply van
      rintro _ ⟨a,rfl⟩
      exact a.property
    · exact zero_on x s f

theorem nilpotent (c : Finset (Set X)) (h : ∀ s ∈ c, IsOpen s ∧ ContractibleSpace s)
    (cov : ⋃₀ (c : Set (Set X)) = Set.univ) : IsNilpotent (single (n+1) x) := by
  obtain ⟨j,y,hy,v⟩ := cover_power x c h
  have he := v (ContinuousMap.id X) (by rw [cov]; exact Set.subset_univ _)
  unfold mapH at he
  rw [induce_id,LinearMap.id_apply] at he
  exact ⟨max 1 c.card,by rw [← hy,he,map_zero]⟩

end Fib

end Monodromy.Singular
