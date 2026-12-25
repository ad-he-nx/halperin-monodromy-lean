module

public import ArbitraryMonodromy.RawBoundary

@[expose] public section

/-! Modulo higher exterior degrees the differential is the pure Koszul differential. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

variable (full : ∀ a : Od t, a ∈ L)

include full

lemma high_polynomial (p : S t) : diff A (evaluate P p) ∈ high P L 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [evaluate_C,map_smul,show (1 : Total A) = embed A 0 A.unit from rfl,
      diff_embed,A.closed,map_zero,smul_zero]
    exact Submodule.zero_mem _
  | add p q hp hq => rw [map_add,map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p a hp =>
    rw [mul_comm,map_mul,evaluate_X,leibniz]
    have hh := high_mul P (generator_high P full a.val) hp
    rw [zero_add] at hh
    refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ hh)
    have h := estimate P full (diff A (symbol P a.val))
    rw [diff_embed,augment_embed,poly_odd_degree P (a.property.add_odd (by decide : Odd (1:ℕ))),
      map_zero,sub_zero] at h
    have hg := high_mul P h (high_all P full (evaluate P p))
    rw [add_zero] at hg
    rw [diff_embed]
    exact hg

omit full in
lemma higher (K : List (Od t)) (sub : K ⊆ L) {x : space (eqs P K)}
    (hx : x ∈ Pure.row (eqs P K) k) : build P K x ∈ high P L k := by
  have hh := times P sub (build_row P hx) (poly_zero P 1 L)
  rw [map_one,mul_one,add_zero] at hh
  exact high_row P le_rfl hh

lemma error (K : List (Od t)) (sub : K ⊆ L) {x : space (eqs P K)}
    (hx : x ∈ Pure.row (eqs P K) k) :
    diff A (build P K x) - build P K (d _ x) ∈ high P L k := by
  induction K generalizing k with
  | nil =>
    by_cases h : k = 0
    · subst k
      change diff A (evaluate P (x : S t)) - evaluate P 0 ∈ _
      rw [map_zero,sub_zero]
      exact high_anti P zero_le_one (high_polynomial P full x)
    · change x ∈ Pure.row ([] : List (S t × ℤ)) k at hx
      rw [Pure.row,ite_eq_right h,Submodule.mem_bot] at hx
      rw [hx,map_zero,map_zero,map_zero,map_zero,sub_zero]
      exact Submodule.zero_mem _
  | cons a K ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := hx
    obtain ⟨ha,hs⟩ := List.cons_subset.mp sub
    have hu := ih hs (k := k) hx
    have hv := ih hs (k := k-1) hy
    have hv' := high_mul P (high_row P le_rfl (odd_one P ha)) hv
    have hh := estimate P full (diff A (symbol P a.val))
    rw [diff_embed,augment_embed] at hh
    have he := high_mul P hh (higher P K hs (k := k-1) hy)
    rw [show (1:ℤ)+(k-1)=k by omega] at he hv'
    have r := Submodule.sub_mem _ (Submodule.add_mem _ hu he) hv'
    change diff A (build P (a::K) (x,y)) -
      build P (a::K) (d (eqn P a :: eqs P K) (x,y)) ∈ _
    rw [d_pair,build_pair,build_pair,map_add,map_add,map_neg,scale_build,
      leibniz,a.property.neg_one_pow,neg_one_smul,diff_embed]
    rw [sub_mul,mul_sub] at r
    convert r using 1
    unfold eqn
    rw [mul_neg]
    abel

end Monodromy.PL.Raw

