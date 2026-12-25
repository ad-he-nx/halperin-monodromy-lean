module

public import ArbitraryMonodromy.FilteredMVNatural

@[expose] public section

/-! A union of two disjoint contractible open sets and the
cohomological calculation for its suspension. -/

noncomputable section
namespace Monodromy.Singular.MV
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {n : ℕ}
open Fib

lemma empty_zero [IsEmpty X] (a : H k X n) : a = 0 := by
  obtain ⟨x,hx,rfl⟩ := rep a
  have he : x = 0 := funext fun σ => isEmptyElim (σ (first n))
  subst x
  rfl

def scalarIso (k : Type u) [Field k] (X : Type v) [TopologicalSpace X]
    [ContractibleSpace X] : k ≃ₗ[k] H k X 0 :=
  LinearEquiv.ofBijective ((LinearMap.id (R := k) (M := k)).smulRight (oneH k X))
    ⟨Contractible.one_injective (Classical.arbitrary X),Contractible.scalar⟩

lemma scalarIso_one (k : Type u) [Field k] (X : Type v) [TopologicalSpace X]
    [ContractibleSpace X] : scalarIso k X 1 = oneH k X := one_smul k (oneH k X)

variable [ContractibleSpace U] [ContractibleSpace V]

omit [ContractibleSpace U] [ContractibleSpace V] in
lemma disjoint_zero (h : Acyclic k U V) (cover : U ∪ V = Set.univ)
    [IsEmpty (U ∩ V : Set X)] : Function.Bijective (restrictH k U V 0) :=
  ⟨restrict_zero_injective k cover,fun y => (exact_restrict h 0 y).mp (empty_zero _)⟩

def components (h : Acyclic k U V) (cover : U ∪ V = Set.univ) [IsEmpty (U ∩ V : Set X)] :
    H k X 0 ≃ₗ[k] k × k :=
  (LinearEquiv.ofBijective _ (disjoint_zero h cover)).trans
    ((scalarIso k U).symm.prodCongr (scalarIso k V).symm)

lemma components_one (h : Acyclic k U V) (cover : U ∪ V = Set.univ)
    [IsEmpty (U ∩ V : Set X)] :
    components h cover (oneH k X) = (1,1) :=
  Prod.ext ((scalarIso k U).symm_apply_eq.mpr (scalarIso_one k U).symm)
    ((scalarIso k V).symm_apply_eq.mpr (scalarIso_one k V).symm)

lemma disjoint_positive (h : Acyclic k U V) [IsEmpty (U ∩ V : Set X)]
    (a : H k X (n+1)) : a = 0 := by
  obtain ⟨x,rfl⟩ := onto_connecting h n a
  rw [empty_zero x,map_zero]

variable (h : Acyclic k U V) (E : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Y)
    (e : H k Y 0 ≃ₗ[k] k × k) (he : e (oneH k Y) = (1,1))

def onComponents : H k (U ∩ V : Set X) 0 ≃ₗ[k] k × k :=
  (homotopyEquiv (ModuleCat.of k k) E 0).symm.trans e

omit [ContractibleSpace U] [ContractibleSpace V] in
include he in
lemma onComponents_one : onComponents E e (oneH k (U ∩ V : Set X)) = (1,1) := he

def generator : k →ₗ[k] H k X 1 :=
  (connecting h 0).comp ((onComponents E e).symm.toLinearMap.comp (LinearMap.inl k k k))

omit [ContractibleSpace U] [ContractibleSpace V] in
lemma generator_apply (a : k) :
    generator h E e a = connecting h 0 ((onComponents E e).symm (a,0)) := rfl

include he in
lemma generator_bijective : Function.Bijective (generator h E e) := by
  let L := onComponents E e
  have hl : L (oneH k (U ∩ V : Set X)) = (1,1) := onComponents_one E e he
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨c,hc⟩ := (connecting_zero h _).mp ha
    have H := congrArg L hc
    change L (c • oneH k (U ∩ V : Set X)) = L (L.symm (a,0)) at H
    rw [map_smul,hl,L.apply_symm_apply] at H
    have he : c = 0 := by simpa using congrArg Prod.snd H
    simpa [he] using (congrArg Prod.fst H).symm
  · intro a
    obtain ⟨z,rfl⟩ := onto_connecting h 0 a
    obtain ⟨⟨b,c⟩,rfl⟩ := L.symm.surjective z
    refine ⟨b-c,?_⟩
    change connecting h 0 (L.symm (b-c,0)) = _
    rw [← sub_eq_zero,← map_sub,connecting_zero]
    refine ⟨-c,L.injective ?_⟩
    rw [map_smul,hl,map_sub,L.apply_symm_apply,L.apply_symm_apply]
    ext <;> simp

def firstIso (h : Acyclic k U V) (E : ContinuousMap.HomotopyEquiv (U ∩ V : Set X) Y)
    (e : H k Y 0 ≃ₗ[k] k × k) (he : e (oneH k Y) = (1,1)) :
    H k X 1 ≃ₗ[k] k :=
  (LinearEquiv.ofBijective _ (generator_bijective h E e he)).symm

end Monodromy.Singular.MV
