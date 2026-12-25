module

public import ArbitraryMonodromy.PureDegree

@[expose] public section

/-! Exterior grading and coefficientwise reduction modulo an ideal. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

/-- Exterior grading before imposing the polynomial weights. -/
def layer : ∀ F : Seq, ℤ → Submodule k (space F)
  | [], i => if i = 0 then ⊤ else ⊥
  | _::F, i => (layer F i).prod (layer F (i-1))

def modSpace (J : Ideal S) : ∀ F : Seq, Submodule k (space F)
  | [] => J.restrictScalars k
  | _::F => (modSpace J F).prod (modSpace J F)

variable {J : Ideal (MvPolynomial ι k)} {g : MvPolynomial ι k}

lemma part_le : part w F i n ≤ layer F i := by
  induction F generalizing i n with
  | nil =>
    by_cases h : i = 0
    · erw [part,layer,ite_eq_left h,ite_eq_left h]; exact le_top
    · erw [part,layer,ite_eq_right h,ite_eq_right h]
  | cons f F ih =>
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := part_pair.mp h
    exact ⟨ih hx,ih hy⟩

lemma layer_top (h : (F.length : ℤ) < i) : layer F i = ⊥ := by
  induction F generalizing i with
  | nil => erw [layer,ite_eq_right (show i ≠ 0 by simp at h; omega)]
  | cons f F ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at h
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a ∈ layer F i at ha
    change b ∈ layer F (i-1) at hb
    rw [ih (by omega)] at ha hb
    exact Prod.ext ha hb

lemma mod_bot (F : Seq) : modSpace (⊥ : Ideal S) F = ⊥ := by
  induction F with
  | nil =>
    apply (Submodule.eq_bot_iff _).mpr
    exact fun _ h => h
  | cons f F ih =>
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact Prod.ext (le_bot_iff.mpr ih ha) (le_bot_iff.mpr ih hb)

lemma scale_layer (g : S) {x : space F} (h : x ∈ layer F i) :
    scale F g x ∈ layer F i := by
  induction F generalizing i with
  | nil =>
    by_cases e : i = 0
    · erw [layer,ite_eq_left e]; trivial
    · erw [layer,ite_eq_right e] at h ⊢
      rw [show x = 0 from h,map_zero]
      exact Submodule.zero_mem _
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨ih (x := a) h.1,ih (x := b) h.2⟩

lemma scale_mod (g : S) {x : space F} (h : x ∈ modSpace J F) :
    scale F g x ∈ modSpace J F := by
  induction F with
  | nil => exact J.mul_mem_left g h
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨ih (x := a) h.1,ih (x := b) h.2⟩

lemma mod_d {x : space F} (h : x ∈ modSpace J F) :
    d F x ∈ modSpace J F := by
  induction F with
  | nil => exact Submodule.zero_mem _
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    erw [d_pair f a b]
    exact ⟨(modSpace J F).add_mem (ih h.1) (scale_mod f.1 h.2),
      (modSpace J F).neg_mem (ih h.2)⟩

lemma mod_cancel (reg : RegularMod J g) {x : space F} (h : scale F g x ∈ modSpace J F) :
    x ∈ modSpace J F := by
  induction F with
  | nil => exact reg x h
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact ⟨ih (x := a) h.1,ih (x := b) h.2⟩

lemma mod_cut (x : space F) :
    x ∈ modSpace (cut J g) F ↔ ∃ z, x - scale F g z ∈ modSpace J F := by
  induction F with
  | nil => exact cut_iff (R := S) (J := J) (x := g) (z := x)
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    change a ∈ modSpace (cut J g) F ∧ b ∈ modSpace (cut J g) F ↔ _
    rw [ih,ih]
    constructor
    · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
      exact ⟨(u,v),hu,hv⟩
    · rintro ⟨⟨u,v⟩,hu,hv⟩
      exact ⟨⟨u,hu⟩,⟨v,hv⟩⟩


end Monodromy.Pure
