module

public import ArbitraryMonodromy.ClosedClasses

@[expose] public section

/-! The homogeneous pieces of an ideal after adjoining one equation. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

def weights (w : ι → ℕ) (a : ι) : ℤ := w a

lemma cast_weight (w : ι → ℕ) (m : ι →₀ ℕ) :
    (Finsupp.weight w m : ℤ) = Finsupp.weight (weights w) m := by
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [weights]

lemma integral {p : S} :
    IsWeightedHomogeneous w p n ↔ IsWeightedHomogeneous (weights w) p (n:ℤ) := by
  constructor
  · intro h d hd
    rw [← cast_weight,h hd]
  · intro h d hd
    exact Int.ofNat_inj.mp ((cast_weight w d).trans (h hd))

lemma homogeneous (p : Poly w n) : IsWeightedHomogeneous (weights w) p.val (n:ℤ) :=
  integral.mp p.property

variable {I : Ideal (MvPolynomial ι ℚ)}

lemma low (hw : ∀ a, 0 < w a) (h : GradedIdeal (weights w) I) (p : Poly w i)
    (q : Poly w n) (hn : n < i) (hq : q.val ∈ cut I p.val) :
    q.val ∈ I := by
  obtain ⟨a,ha⟩ := cut_iff.mp hq
  have hc := h ha n
  have hp : ∀ a, 0 < weights w a := fun a => by unfold weights; exact_mod_cast hw a
  rwa [map_sub,(homogeneous q).weightedHomogeneousComponent_same,
      component_mul (homogeneous p),component_neg hp (by omega),mul_zero,sub_zero] at hc

lemma cut_high (h : GradedIdeal (weights w) I) (p : Poly w i) (q : Poly w (i+j))
    (hq : q.val ∈ cut I p.val) :
    ∃ r : Poly w j, q.val - p.val * r.val ∈ I := by
  obtain ⟨a,ha⟩ := cut_iff.mp hq
  have hc := h ha ((i+j:ℕ) : ℤ)
  rw [map_sub,(homogeneous q).weightedHomogeneousComponent_same,
      component_mul (homogeneous p),Nat.cast_add,add_sub_cancel_left] at hc
  exact ⟨⟨component (weights w) j a,integral.mpr (weightedHomogeneousComponent_mem _ _ _)⟩,hc⟩

lemma cut_list (p : S) (L : List S) : Ideal.ofList (p::L) ⊔ I = Ideal.ofList L ⊔ cut I p := by
  simp [cut,sup_assoc,sup_left_comm]

end Monodromy.PL.Closed

