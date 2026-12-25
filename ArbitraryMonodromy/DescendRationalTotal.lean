module

public import ArbitraryMonodromy.RationalTopological

@[expose] public section

/-! The finite total dimension formulation of rational ellipticity.
The rational homotopy sum starts at π₂. For a simply connected space
the omitted fundamental group is trivial. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.Fib Singular.Hurewicz Module
open scoped DirectSum

namespace TotalDimension
variable (M : ℕ → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]

def project (n : ℕ) : (⨁ i, M i) →ₗ[ℚ] ((i : Fin n) → M i) :=
  LinearMap.pi fun i => DirectSum.component ℚ ℕ M i.val

lemma project_onto (n : ℕ) : Function.Surjective (project M n) := by
  intro x
  refine ⟨∑ i : Fin n, DirectSum.lof ℚ ℕ M i (x i),?_⟩
  funext j
  change DirectSum.component ℚ ℕ M j _ = x j
  rw [map_sum,Finset.sum_eq_single j]
  · exact DirectSum.of_eq_same _ _
  · intro i _ h
    exact DirectSum.of_eq_of_ne _ _ _ (fun he => h (Fin.ext he.symm))
  · simp

lemma project_inj (n : ℕ) (h : ∀ i ≥ n, Subsingleton (M i)) :
    Function.Injective (project M n) := by
  intro x y he
  apply DirectSum.ext
  intro i
  by_cases hi : i < n
  · exact congrFun he ⟨i,hi⟩
  exact (h i (not_lt.mp hi)).elim _ _

lemma finite_support [FiniteDimensional ℚ (⨁ i, M i)] :
    (Function.support (fun i => finrank ℚ (M i))).Finite := by
  let V := fun i => LinearMap.range (DirectSum.lof ℚ ℕ M i)
  have hi : iSupIndep V := by
    intro i
    have le : (⨆ j, ⨆ _ : j ≠ i, V j) ≤ LinearMap.ker (DirectSum.component ℚ ℕ M i) := by
      refine iSup_le fun j => iSup_le fun h => ?_
      rintro _ ⟨x,rfl⟩
      exact DirectSum.of_eq_of_ne _ _ _ h.symm
    apply Submodule.disjoint_def.mpr
    rintro z ⟨x,rfl⟩ hz
    rw [show x = 0 from (DirectSum.of_eq_same i x).symm.trans (le hz),map_zero]
  apply (WellFoundedGT.finite_ne_bot_of_iSupIndep hi).subset
  intro i h hv
  have he : finrank ℚ (M i) = finrank ℚ (V i) :=
    (LinearEquiv.ofInjective (DirectSum.lof ℚ ℕ M i) (DirectSum.of_injective i)).finrank_eq
  exact h (he.trans (Submodule.finrank_eq_zero.mpr hv))

lemma bounded [∀ i, FiniteDimensional ℚ (M i)]
    (h : (Function.support (fun i => finrank ℚ (M i))).Finite) :
    ∃ n : ℕ, ∀ i ≥ n, Subsingleton (M i) := by
  obtain ⟨n,hn⟩ := h.bddAbove
  refine ⟨n+1,fun i hi => (finrank_zero_iff (R:=ℚ)).mp ?_⟩
  exact Function.notMem_support.mp fun ha => (not_le_of_gt hi) (hn ha)

lemma finite_iff : FiniteDimensional ℚ (⨁ i, M i) ↔
    (∀ i, FiniteDimensional ℚ (M i)) ∧ (Function.support (fun i => finrank ℚ (M i))).Finite := by
  constructor
  · intro h
    exact ⟨fun i => FiniteDimensional.of_injective (DirectSum.lof ℚ ℕ M i)
      (DirectSum.of_injective i),finite_support M⟩
  · rintro ⟨fin,supp⟩
    obtain ⟨n,hn⟩ := bounded M supp
    exact FiniteDimensional.of_injective _ (project_inj M n hn)

lemma rank [∀ i, FiniteDimensional ℚ (M i)] (n : ℕ) (h : ∀ i ≥ n, Subsingleton (M i)) :
    finrank ℚ (⨁ i, M i) = ∑ i ∈ Finset.range n, finrank ℚ (M i) := by
  let e := LinearEquiv.ofBijective (project M n) ⟨project_inj M n h,project_onto M n⟩
  rw [e.finrank_eq,finrank_pi_fintype,Finset.sum_range]

end TotalDimension

variable {Y B E : Type} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace E]

lemma betti_support (Y : Type) [TopologicalSpace Y] :
    Function.support (Pure.numbers ℚ Y) =
      (Nat.cast : ℕ → ℤ) '' Function.support (fun i => finrank ℚ (H ℚ Y i)) := by
  ext i
  cases i with
  | negSucc i =>
    exact iff_of_false (fun h => h rfl) (by rintro ⟨n,_,h⟩; omega)
  | ofNat i =>
    refine ⟨fun h => ⟨i,h,rfl⟩,?_⟩
    rintro ⟨n,h,e⟩
    obtain rfl : n = i := Int.ofNat_injective e
    exact h

theorem finite_total_iff (Y : Type) [TopologicalSpace Y] :
    FiniteDimensional ℚ (Total ℚ Y) ↔
      (∀ i, FiniteDimensional ℚ (H ℚ Y i)) ∧ BettiFinite Y := by
  rw [TotalDimension.finite_iff,BettiFinite,betti_support,
    Set.finite_image_iff (Nat.cast_injective (R:=ℤ)).injOn]

theorem elliptic_total_iff (y : Y) :
    RationallyElliptic y ↔
      FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i) ∧ FiniteDimensional ℚ (Total ℚ Y) := by
  rw [TotalDimension.finite_iff,finite_total_iff]
  exact ⟨fun e => ⟨⟨e.homotopy,e.bounded⟩,e.cohomology,e.finite⟩,
    fun ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem collapse_elliptic_total [PathConnectedSpace B] {π : C(E,B)} (h : DiskLifting π)
    (b : B) [SimplyConnectedSpace (fibre π b)] (y : fibre π b)
    (homotopy : FiniteDimensional ℚ (⨁ i : ℕ, rationalGroup y i))
    (cohomology : FiniteDimensional ℚ (Total ℚ (fibre π b)))
    (pos : 0 < Pure.euler (Pure.numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj :=
  collapse_elliptic h b y ((elliptic_total_iff y).mpr ⟨homotopy,cohomology⟩) pos

end Monodromy.PL
