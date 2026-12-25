module

public import ArbitraryMonodromy.DescendPrev
public import ArbitraryMonodromy.FilteredEulerCancel

@[expose] public section

/-! The finite-dimensional Euler characteristic is preserved by every
transition of a filtered cochain spectral sequence. -/

noncomputable section
namespace Monodromy.Filtered
open Module
universe u v
variable {k : Type u} [Field k] (A : Filtered.{u,v} k) (r : ℤ) (i : Index)

abbrev shiftIndex (r : ℤ) : Index := (r,1-r)
def fromCycle : A.Z (r+1) i →ₗ[k] LinearMap.ker (A.δ (show Rel r i (i + shiftIndex r) from rfl)) :=
  (A.forgetZ r i).codRestrict _ (fun x => forgetZ_cycle _ x)

lemma fromCycle_surj : Function.Surjective (A.fromCycle r i) := by
  intro y
  obtain ⟨x,hx⟩ := lift_cycle (show Rel r i (i + shiftIndex r) from rfl) y.val y.property
  exact ⟨x,Subtype.ext hx⟩

lemma fromCycle_ker : LinearMap.ker (A.fromCycle r i) ≤ LinearMap.ker (A.cl (r+1) i) := by
  intro x hx
  rw [LinearMap.mem_ker,cl_zero]
  exact (lift_boundary (prev_rel _ _) x).mp ⟨0,(map_zero _).trans
    (congrArg Subtype.val (LinearMap.mem_ker.mp hx)).symm⟩

abbrev outMap := A.δ (show Rel r i (i + shiftIndex r) from rfl)
def pageQuot : LinearMap.ker (A.outMap r i) →ₗ[k] A.E (r+1) i :=
  (A.fromCycle r i).liftOfSurjective (A.fromCycle_surj r i) ⟨_,A.fromCycle_ker r i⟩

lemma pageQuot_apply (x : A.Z (r+1) i) :
    A.pageQuot r i (A.fromCycle r i x) = A.cl (r+1) i x :=
  LinearMap.equivOfSurjective_apply (A.fromCycle_surj r i) (A.fromCycle_ker r i)

lemma pageQuot_surj : Function.Surjective (A.pageQuot r i) := by
  intro x
  obtain ⟨y,rfl⟩ := repr x
  exact ⟨_,A.pageQuot_apply r i y⟩

lemma pageQuot_kernel :
    (LinearMap.ker (A.pageQuot r i)).map (LinearMap.ker (A.outMap r i)).subtype =
      LinearMap.range (A.δ (show Rel r (i-shiftIndex r) i from sub_add_cancel _ _)) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨z,rfl⟩ := A.fromCycle_surj r i y
    erw [LinearMap.mem_ker,A.pageQuot_apply,cl_zero] at hy
    exact (lift_boundary _ _).mpr hy
  · rintro ⟨y,rfl⟩
    let h : Rel r (i-shiftIndex r) i := sub_add_cancel _ _
    obtain ⟨z,hz⟩ := lift_cycle (show Rel r i (i+shiftIndex r) from rfl)
      (A.δ h y) (by
        obtain ⟨z,rfl⟩ := repr y
        rw [δ_cl,δ_cl,cl_zero]
        simp only [A.square]
        exact Submodule.zero_mem _)
    refine ⟨A.fromCycle r i z,?_,hz⟩
    erw [LinearMap.mem_ker,A.pageQuot_apply,cl_zero]
    exact (lift_boundary h z).mp ⟨y,hz.symm⟩

def dimension : ℕ := finrank k (A.E r i)
def outRank : ℕ := finrank k (LinearMap.range (A.outMap r i))

lemma outRank_eq {j : Index} (h : Rel r j i) :
    finrank k (LinearMap.range (A.δ h)) = A.outRank r j := by
  have he : j + shiftIndex r = i := h
  subst i
  rfl

lemma incoming_eq :
    finrank k (LinearMap.ker (A.pageQuot r i)) = A.outRank r (i-shiftIndex r) := by
  rw [(Submodule.equivMapOfInjective _ (LinearMap.ker (A.outMap r i)).subtype_injective
    (LinearMap.ker (A.pageQuot r i))).finrank_eq,A.pageQuot_kernel]
  exact A.outRank_eq _ _ _

variable [FiniteDimensional k (A.E r i)]

lemma finite_next : FiniteDimensional k (A.E (r+1) i) :=
  Module.Finite.of_surjective _ (A.pageQuot_surj r i)

lemma dimension_eq :
    A.dimension r i = A.dimension (r+1) i + A.outRank r (i-shiftIndex r) + A.outRank r i := by
  have he := (A.pageQuot r i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (A.pageQuot_surj r i),finrank_top,A.incoming_eq] at he
  unfold dimension
  rw [he,add_comm]
  exact (A.outMap r i).finrank_range_add_finrank_ker.symm

end Monodromy.Filtered
