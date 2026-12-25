module

public import ArbitraryMonodromy.PureKoszul

@[expose] public section

/-! Homogeneous projections commute with the Koszul differential, lowering exterior degree by one. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

def Homogeneous (w : ι → ℤ) (F : Seq) : Prop :=
  ∀ f ∈ F, IsWeightedHomogeneous w f.1 f.2

lemma Homogeneous.tail {f : S × ℤ} (h : Homogeneous w (f::F)) : Homogeneous w F :=
  fun _ hf => h _ (List.mem_cons_of_mem _ hf)

/-- Exterior degree i and internal weight n. -/
def part (w : ι → ℤ) : ∀ F : Seq, ℤ → ℤ → Submodule k (space F)
  | [], i, n => if i = 0 then weightedHomogeneousSubmodule k w n else ⊥
  | f :: F, i, n => (part w F i n).prod (part w F (i-1) (n-f.2))

def project (w : ι → ℤ) : ∀ F : Seq, ℤ → ℤ → (space F →ₗ[k] space F)
  | [], i, n => if i = 0 then component w n else 0
  | f :: F, i, n => (project w F i n).prodMap (project w F (i-1) (n-f.2))

lemma part_pair {f : S × ℤ} {x y : space F} :
    (x,y) ∈ part w (f::F) i n ↔ x ∈ part w F i n ∧ y ∈ part w F (i-1) (n-f.2) := Iff.rfl

lemma project_pair (f : S × ℤ) (x y : space F) :
    project w (f::F) i n (x,y) = (project w F i n x,project w F (i-1) (n-f.2) y) := rfl

lemma projected (x : space F) : project w F i n x ∈ part w F i n := by
  induction F generalizing i n with
  | nil =>
    rw [project,part]
    by_cases h : i = 0
    · erw [ite_eq_left h,ite_eq_left h]
      exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
    · erw [ite_eq_right h,ite_eq_right h]
      exact Submodule.zero_mem _
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    exact part_pair.mpr ⟨ih x,ih y⟩

lemma project_of_mem {x : space F} (h : x ∈ part w F i n) : project w F i n x = x := by
  induction F generalizing i n with
  | nil =>
    rw [project]
    rw [part] at h
    by_cases hi : i = 0
    · erw [ite_eq_left hi] at h ⊢
      exact (show IsWeightedHomogeneous w x n from h).weightedHomogeneousComponent_same
    · erw [ite_eq_right hi] at h ⊢
      exact (show x = 0 from h).symm
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := part_pair.mp h
    exact Prod.ext (ih hx) (ih hy)

lemma project_scale {f : S} {j : ℤ} (hf : IsWeightedHomogeneous w f j) (x : space F) :
    project w F i n (scale F f x) = scale F f (project w F i (n-j) x) := by
  induction F generalizing i n with
  | nil =>
    rw [project,project]
    by_cases hi : i = 0
    · erw [ite_eq_left hi,ite_eq_left hi]
      exact component_mul hf _ _
    · erw [ite_eq_right hi,ite_eq_right hi]
      exact (map_zero (scale [] f)).symm
  | cons g F ih =>
    obtain ⟨x,y⟩ := x
    erw [scale_pair,project_pair,project_pair,scale_pair,ih,ih,sub_right_comm n g.2 j]

lemma project_d (hf : Homogeneous w F) (x : space F) :
    project w F (i-1) n (d F x) = d F (project w F i n x) := by
  induction F generalizing i n with
  | nil => exact map_zero _
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    erw [d_pair f x y,project_pair,project_pair f x y,d_pair,map_add,map_neg,
      ih hf.tail,ih hf.tail,project_scale (hf f (by simp))]

lemma d_mem (hf : Homogeneous w F) {x : space F} (h : x ∈ part w F i n) :
    d F x ∈ part w F (i-1) n := by
  have H := projected (w := w) (i := i-1) (n := n) (d F x)
  rw [project_d hf,project_of_mem h] at H
  exact H

lemma outside (h : i < 0 ∨ (F.length : ℤ) < i) : part w F i n = ⊥ := by
  induction F generalizing i n with
  | nil => erw [part,ite_eq_right (show i ≠ 0 by simp at h; omega)]
  | cons f F ih =>
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := part_pair.mp hx
    simp only [List.length_cons, Nat.cast_add,Nat.cast_one] at h
    rw [ih (by omega)] at hx hy
    exact Prod.ext hx hy


end Monodromy.Pure
