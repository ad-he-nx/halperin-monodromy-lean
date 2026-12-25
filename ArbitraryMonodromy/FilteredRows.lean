module

public import ArbitraryMonodromy.FilteredPerturbation

@[expose] public section

/-! Exterior rows, without restricting polynomial weight. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i j n : ℤ} {w : ι → ℤ}

def row : ∀ F : Seq, ℤ → Submodule k (space F)
  | [], i => if i = 0 then ⊤ else ⊥
  | _ :: F, i => (row F i).prod (row F (i-1))

lemma row_pair {f : S × ℤ} {x y : space F} :
    (x,y) ∈ row (f::F) i ↔ x ∈ row F i ∧ y ∈ row F (i-1) := Iff.rfl

lemma part_le_row : part w F i n ≤ row F i := by
  induction F generalizing i n with
  | nil =>
    by_cases h : i = 0
    · erw [row,ite_eq_left h]
      exact le_top
    erw [part,ite_eq_right h]
    exact bot_le
  | cons f F ih =>
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := part_pair.mp h
    exact row_pair.mpr ⟨ih hx,ih hy⟩

lemma row_outside (h : i < 0 ∨ (F.length : ℤ) < i) : row F i = ⊥ := by
  induction F generalizing i with
  | nil => erw [row,ite_eq_right (show i ≠ 0 by simp at h; omega)]
  | cons f F ih =>
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,hy⟩ := row_pair.mp hx
    simp only [List.length_cons, Nat.cast_add,Nat.cast_one] at h
    rw [ih (by omega)] at hx hy
    exact Prod.ext hx hy

lemma scale_row (g : S) {x : space F} (hx : x ∈ row F i) : scale F g x ∈ row F i := by
  induction F generalizing i with
  | nil =>
    by_cases h : i = 0
    · erw [row,ite_eq_left h]
      exact Submodule.mem_top
    erw [row,ite_eq_right h] at hx
    rw [show x = 0 from hx,map_zero]
    exact Submodule.zero_mem _
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := row_pair.mp hx
    exact row_pair.mpr ⟨ih hx,ih hy⟩

lemma d_row {x : space F} (hx : x ∈ row F i) : d F x ∈ row F (i-1) := by
  induction F generalizing i with
  | nil => exact Submodule.zero_mem _
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := row_pair.mp hx
    erw [d_pair]
    exact row_pair.mpr ⟨Submodule.add_mem _ (ih hx) (scale_row _ hy),
      Submodule.neg_mem _ (ih hy)⟩

lemma project_row (x : space F) (hx : x ∈ row F i) (hne : j ≠ i) (m : ℤ) :
    project w F j m x = 0 := by
  induction F generalizing i j m with
  | nil =>
    by_cases h : i = 0
    · subst i
      erw [project,ite_eq_right hne]
      rfl
    erw [row,ite_eq_right h] at hx
    rw [show x = 0 from hx,map_zero]
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := row_pair.mp hx
    exact Prod.ext (ih x hx hne m) (ih y hy (by omega) _)

end Monodromy.Pure
