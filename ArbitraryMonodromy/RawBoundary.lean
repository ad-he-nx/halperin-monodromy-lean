module

public import ArbitraryMonodromy.RawHigh

@[expose] public section

/-! The polynomial part kills boundaries modulo the pure equations. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

lemma poly_odd_degree (ho : Odd i) (x : A.obj i) : poly P i x = 0 :=
  (Closed.parity (even t) (Closed.integral.mpr (poly_homogeneous P x))).resolve_left
    (Nat.not_even_iff_odd.mpr ho)

lemma poly_d (full : ∀ a : Od t, a ∈ L) (i : ℕ) (x : A.obj i) :
    poly P (i+1) (A.d i x) ∈ relations (eqs P L) := by
  induction i,x using P.induction with
  | unit => rw [A.closed,map_zero]; exact Ideal.zero_mem _
  | gen a =>
    rcases Nat.even_or_odd (t a) with h|h
    · rw [poly_odd_degree P (h.add_odd (by decide : Odd (1:ℕ)))]
      exact Ideal.zero_mem _
    · apply Ideal.subset_span
      exact List.mem_map.mpr ⟨eqn P ⟨a,h⟩,List.mem_map.mpr ⟨⟨a,h⟩,full _,rfl⟩,rfl⟩
  | zero i => rw [map_zero,map_zero]; exact Ideal.zero_mem _
  | add i x y h g => rw [map_add,map_add]; exact Ideal.add_mem _ h g
  | smul i c x h => rw [map_smul,map_smul,Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h
  | mul i j n e y z h g =>
    subst n
    rw [A.leibniz,map_add,map_smul,poly_mul,poly_mul,Algebra.smul_def]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ g))

lemma augment_build (x : space (eqs P L)) :
    augment P (build P L x) = readPoly (eqs P L) x := by
  induction L with
  | nil => exact augment_evaluate P x
  | cons a L ih =>
    obtain ⟨x,y⟩ := x
    rw [build_pair,map_add,augment_mul,augment_embed,poly_odd P _ a.property,zero_mul,add_zero,ih]
    rfl

lemma read_nonzero_row {x : space (eqs P L)} (hx : x ∈ Pure.row (eqs P L) k) (hk : k ≠ 0) :
    readPoly _ x = 0 := by
  induction L with
  | nil =>
    change x ∈ Pure.row ([] : List (S t × ℤ)) k at hx
    rw [Pure.row,ite_eq_right hk,Submodule.mem_bot] at hx
    rw [hx,map_zero]
  | cons a L ih =>
    obtain ⟨x,y⟩ := x
    exact ih hx.1

lemma read_columns (x : columns (wt t) (eqs P L) k) :
    augment P (build P L (combine _ _ _ x)) = readPoly (eqs P L) (x 0).val := by
  rw [augment_build,combine_apply,map_sum]
  apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))
  intro i _ hi
  exact read_nonzero_row P (part_le_row (x i).property) (by omega)

lemma estimate (full : ∀ a : Od t, a ∈ L) (x : Total A) :
    x - evaluate P (augment P x) ∈ high P L 1 := by
  obtain ⟨z,rfl⟩ := build_surjective P full x
  suffices hh : ∀ (K : List (Od t)), K ⊆ L → ∀ y : space (eqs P K),
      build P K y - evaluate P (augment P (build P K y)) ∈ high P L 1 from
    hh L (List.Subset.refl L) z
  intro K
  induction K with
  | nil =>
    intro _ p
    change S t at p
    change evaluate P p - evaluate P (augment P (evaluate P p)) ∈ high P L 1
    rw [augment_evaluate,sub_self]; exact Submodule.zero_mem _
  | cons a K ih =>
    rintro h ⟨p,q⟩
    rw [build_pair,map_add,augment_mul,augment_embed,poly_odd P _ a.property,
      zero_mul,add_zero,add_sub_right_comm]
    apply Submodule.add_mem _ (ih (List.cons_subset.mp h).2 p)
    have h1 := high_row P le_rfl (odd_one P (full a))
    have h2 := high_mul P h1 (high_all P full (build P K q))
    rwa [add_zero] at h2

end Monodromy.PL.Raw

