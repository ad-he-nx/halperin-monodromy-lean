module

public import ArbitraryMonodromy.Theorems

@[expose] public section

/-! Equivariant homogeneous projectors, with finite support. These are
constructed from the graded presentation for any given monodromy group. -/

namespace Monodromy
open Module Transfer Hilbert MvPolynomial
universe u v z
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type z} [Group G] {V : ℤ → Submodule k A}

theorem WeightedCI.adapted (H : WeightedCI V) :
    ∃ (β : Type u) (_ : Fintype β) (b : Basis β k A) (δ : β → ℤ), Adapted b δ V := by
  obtain ⟨ι,_,w,I,F,P,_,⟨e⟩⟩ := H.minimize
  have := H.finite
  have := Module.Finite.equiv e.alg.toLinearEquiv
  obtain ⟨β,_,b,δ,hb,sp,li,_⟩ := basis_through P.span (isWeightedHomogeneous_one k w)
    (fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨B,_,ad⟩ := adapted_basis P.graded hb sp li
  let L := e.alg.symm.toLinearEquiv
  refine ⟨β,inferInstance,B.map L,δ,fun d => ?_⟩
  have eq : V d = (piece w I d).map L.toLinearMap := by
    ext x
    constructor
    · exact fun hx => ⟨e.alg x,(e.mem d x).mpr hx,e.alg.symm_apply_apply _⟩
    · rintro ⟨y,hy,rfl⟩
      exact (e.symm.mem _ _).mpr hy
  rw [eq, ad d, Submodule.map_span, ← Set.range_comp]
  rfl

theorem WeightedCI.unit (H : WeightedCI V) : (1 : A) ∈ V 0 := by
  obtain ⟨ι,_,w,I,F,_,_,⟨e⟩⟩ := H.minimize
  rw [← e.mem, map_one]
  exact mem_piece.mpr ⟨1,isWeightedHomogeneous_one _ _,map_one _⟩

theorem WeightedCI.below_zero (H : WeightedCI V) (d : ℤ) (hd : d < 0) : V d = ⊥ := by
  obtain ⟨ι,_,w,I,F,P,_,⟨e⟩⟩ := H.minimize
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  rw [← e.mem, Hilbert.negative P.positive I hd, Submodule.mem_bot] at hx
  exact e.alg.injective (hx.trans (map_zero _).symm)

structure Projectors (P : GradedAction k G A) where
  degrees : Finset ℤ
  proj : ℤ → End k A
  mem : ∀ i x, proj i x ∈ P.grade i
  on_grade : ∀ i d x, x ∈ P.grade d → proj i x = if d = i then x else 0
  equiv : ∀ i g x, proj i (P.rep g x) = P.rep g (proj i x)
  sum : ∀ x, ∑ i ∈ degrees, proj i x = x

theorem GradedAction.projectors (P : GradedAction k G A) (H : WeightedCI P.grade) :
    Nonempty (Projectors P) := by
  classical
  obtain ⟨β,_,b,δ,ad⟩ := H.adapted
  let s := Finset.univ.image δ
  let p : ℤ → End k A := fun i => b.constr k (fun j => if δ j = i then b j else 0)
  have e (i j) : p i (b j) = if δ j = i then b j else 0 := b.constr_basis _ _ _
  have onGrade (i d x) (h : x ∈ P.grade d) : p i x = if d = i then x else 0 := by
    rw [ad d] at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      rw [e, j.property]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]; split <;> simp
    | smul a x _ hx => rw [map_smul, hx]; split <;> simp
  refine ⟨⟨s,p,?_,onGrade,?_,?_⟩⟩
  · intro i x
    rw [← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul,e]
    apply Submodule.smul_mem
    split
    · rename_i h; rw [← h]; exact ad.self j
    · exact Submodule.zero_mem _
  · intro i g
    have eq : (p i).comp (P.rep g) = (P.rep g).comp (p i) := by
      apply b.ext
      intro j
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e,
        onGrade _ _ _ (P.stable g _ _ (ad.self j))]
      split <;> simp
    exact fun x => DFunLike.congr_fun eq x
  · have eq : ∑ i ∈ s, p i = LinearMap.id := by
      apply b.ext
      intro j
      rw [LinearMap.sum_apply]
      simp only [e, Finset.sum_ite_eq, LinearMap.id_apply]
      exact ite_eq_left (Finset.mem_image_of_mem δ (Finset.mem_univ _))
    exact fun x => by rw [← LinearMap.sum_apply, eq, LinearMap.id_apply]

end Monodromy
