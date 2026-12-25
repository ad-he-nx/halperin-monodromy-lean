module

public import ArbitraryMonodromy.RawBuild

@[expose] public section

/-! Multiplication respects the number of exterior generators. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

def R (L : List (Od t)) (k : ℤ) := (Pure.row (eqs P L) k).map (build P L)

lemma build_row {x : space (eqs P L)} (hx : x ∈ Pure.row (eqs P L) k) :
    build P L x ∈ R P L k := ⟨x,hx,rfl⟩

lemma cons_left {z : Total A} (hz : z ∈ R P L k) : z ∈ R P (a::L) k := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨(x,0),⟨hx,Submodule.zero_mem _⟩,by rw [build_pair,map_zero,mul_zero,add_zero]⟩

lemma cons_right {z : Total A} (hz : z ∈ R P L k) :
    symbol P a.val * z ∈ R P (a::L) (k+1) := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨(0,x),⟨Submodule.zero_mem _,?_⟩,by rw [build_pair,map_zero,zero_add]⟩
  change x ∈ Pure.row (eqs P L) (k+1-1)
  rwa [add_sub_cancel_right]

lemma odd_swap (a b : Od t) :
    symbol P a.val * symbol P b.val = -(symbol P b.val * symbol P a.val) := by
  unfold symbol
  rw [embed_mul A rfl,embed_mul A (Nat.add_comm (t b.val) _),A.comm,
    (a.property.mul b.property).neg_one_pow,neg_one_smul,map_neg]

lemma odd_square (a : Od t) : symbol P a.val * symbol P a.val = 0 := by
  have he := odd_swap P a a
  have hz : (2:ℚ) • (symbol P a.val * symbol P a.val) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]
    exact he
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

lemma odd_row (ha : a ∈ L) {z : Total A} (hz : z ∈ R P L k) :
    symbol P a.val * z ∈ R P L (k+1) := by
  induction L generalizing k z with
  | nil => simp at ha
  | cons b L ih =>
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩ := hz
    rw [build_pair,mul_add]
    rcases List.mem_cons.mp ha with h|h
    · subst b
      rw [← mul_assoc,odd_square,zero_mul,add_zero]
      exact cons_right P (build_row P hx)
    · apply Submodule.add_mem
      · exact cons_left P (ih h (build_row P hx))
      rw [← mul_assoc,odd_swap,neg_mul,mul_assoc]
      apply Submodule.neg_mem
      have hh := ih h (build_row P (L := L) (k := k-1) hy)
      rw [sub_add_cancel] at hh
      exact cons_right P hh

lemma poly_row (p : S t) {z : Total A} (hz : z ∈ R P L k) :
    evaluate P p * z ∈ R P L k := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [← scale_build]
  exact build_row P (scale_row _ hx)

lemma poly_zero (p : S t) (L : List (Od t)) : evaluate P p ∈ R P L 0 := by
  induction L with
  | nil => exact ⟨p,by change p ∈ Pure.row ([] : List (S t × ℤ)) 0; rw [Pure.row,ite_eq_left rfl]; trivial,rfl⟩
  | cons a L ih => exact cons_left P ih

lemma odd_one (ha : a ∈ L) : symbol P a.val ∈ R P L 1 := by
  have h := odd_row P ha (poly_zero P 1 L)
  rwa [map_one,mul_one,zero_add] at h

lemma times {K : List (Od t)} (sub : K ⊆ L) {x y : Total A}
    (hx : x ∈ R P K k) (hy : y ∈ R P L m) : x*y ∈ R P L (k+m) := by
  induction K generalizing k x with
  | nil =>
    obtain ⟨p,hp,rfl⟩ := hx
    by_cases h : k = 0
    · subst k
      rw [zero_add]
      exact poly_row P p hy
    · change p ∈ Pure.row ([] : List (S t × ℤ)) k at hp
      rw [Pure.row,ite_eq_right h,Submodule.mem_bot] at hp
      rw [hp,map_zero,zero_mul]
      exact Submodule.zero_mem _
  | cons a K ih =>
    obtain ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩ := hx
    have H := List.cons_subset.mp sub
    rw [build_pair,add_mul,mul_assoc]
    apply Submodule.add_mem
    · exact ih H.2 (build_row P hp)
    · have h := odd_row P H.1 (ih H.2 (build_row P (L := K) (k := k-1) hq))
      rwa [show k-1+m+1=k+m by omega] at h

end Monodromy.PL.Raw

