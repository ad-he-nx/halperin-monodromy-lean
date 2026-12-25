module

public import ArbitraryMonodromy.PureDegree

@[expose] public section

/-! Cycles, boundaries and dimensions in a single bidegree. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

def rank (w : ι → ℤ) (F : Seq) (i n : ℤ) := finrank k (part w F i n)
def cycles (w : ι → ℤ) (F : Seq) (i n : ℤ) := part w F i n ⊓ LinearMap.ker (d F)
def boundaries (w : ι → ℤ) (F : Seq) (i n : ℤ) := (part w F (i+1) n).map (d F)
def incoming (w : ι → ℤ) (F : Seq) (i n : ℤ) := finrank k (boundaries w F i n)
def betti (w : ι → ℤ) (F : Seq) (i n : ℤ) :=
  finrank k (cycles w F i n) - incoming w F i n

lemma boundaries_le (hf : Homogeneous w F) : boundaries w F i n ≤ cycles w F i n := by
  rintro _ ⟨x,hx,rfl⟩
  have H := d_mem hf hx
  rw [add_sub_cancel_right] at H
  exact ⟨H,square x⟩

lemma rank_outside (h : i < 0 ∨ (F.length : ℤ) < i) : rank w F i n = 0 := by
  rw [rank,outside h,finrank_bot]

lemma betti_outside (h : i < 0 ∨ (F.length : ℤ) < i) : betti w F i n = 0 := by
  rw [betti,cycles,outside h,bot_inf_eq,finrank_bot,Nat.zero_sub]

lemma incoming_outside (hf : Homogeneous w F) (h : i < 0 ∨ (F.length : ℤ) < i) :
    incoming w F i n = 0 := by
  have H := boundaries_le (i := i) (n := n) hf
  rw [cycles,outside h,bot_inf_eq] at H
  rw [incoming,le_bot_iff.mp H,finrank_bot]


end Monodromy.Pure
