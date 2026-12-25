module

public import ArbitraryMonodromy.DescendModelEquiv
public import Mathlib.RingTheory.GradedAlgebra.Basic

@[expose] public section

/-! The integer grading on the singular cohomology algebra, with
zero components in negative degrees. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y] {i j l n : ℕ}


def grade (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :
    ℤ → Submodule k (Total k Y)
  | .ofNat n => (single n).range
  | .negSucc _ => ⊥

lemma single_mem (x : H k Y n) : single n x ∈ grade k Y n :=
  LinearMap.mem_range.mpr ⟨x,rfl⟩

lemma grade_spans (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :
    iSup (grade k Y) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | of i x => exact (le_iSup (grade k Y) i) (single_mem x)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

lemma grade_independent (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :
    iSupIndep (grade k Y) := by
  intro i
  cases i with
  | negSucc i => exact disjoint_bot_left
  | ofNat i =>
    have le : (⨆ j, ⨆ _ : j ≠ Int.ofNat i, grade k Y j) ≤
        LinearMap.ker (DirectSum.component k ℕ (H k Y) i) := by
      refine iSup_le (fun j => iSup_le (fun hj => ?_))
      cases j with
      | negSucc _ => exact bot_le
      | ofNat j =>
        intro z hz
        obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
        exact DirectSum.of_eq_of_ne j i x (fun h => hj (congrArg Int.ofNat h.symm))
    apply Submodule.disjoint_def.mpr
    intro z hz ht
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
    have e : x = 0 := (DirectSum.of_eq_same i x).symm.trans (le ht)
    rw [e,map_zero]

lemma grade_monoid (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y] :
    SetLike.GradedMonoid (grade k Y) where
  one_mem := single_mem (oneH k Y)
  mul_mem := by
    intro i j x y hx hy
    cases i with
    | negSucc _ =>
      rw [show x = 0 from hx,zero_mul]
      exact Submodule.zero_mem _
    | ofNat i =>
      cases j with
      | negSucc _ =>
        rw [show y = 0 from hy,mul_zero]
        exact Submodule.zero_mem _
      | ofNat j =>
        obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hx
        obtain ⟨b,rfl⟩ := LinearMap.mem_range.mp hy
        rw [single_mul]
        exact single_mem _

@[instance_reducible]
def asDecomposition {A : Type*} [AddCommGroup A] [Module k A]
    (V : ℤ → Submodule k A) (hi : iSupIndep V) (hs : iSup V = ⊤) :
    DirectSum.Decomposition V :=
  DirectSum.IsInternal.chooseDecomposition V
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs)

scoped instance grading : GradedRing (grade k Y) where
  toGradedMonoid := grade_monoid k Y
  toDecomposition := asDecomposition (k := k) (A := Total k Y) (grade k Y) (grade_independent k Y) (grade_spans k Y)

lemma Model.grade_map {A : Type u} [CommRing A] [Algebra k A]
    (e : Total k Y ≃ₐ[k] A) (d : ℤ) :
    (Model.ofAlgebraEquiv e).grade d = (Fib.grade k Y d).map e.toLinearEquiv.toLinearMap := by
  cases d with
  | ofNat n => exact Model.grade_ofAlgebraEquiv e n
  | negSucc n => exact (Submodule.map_bot _).symm

end Monodromy.Singular.Fib
