module

public import ArbitraryMonodromy.DescendPureSupport

@[expose] public section

/-! Even polynomial weights force every odd graded piece of the
quotient, and of a space with the same Hilbert function, to vanish. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module
variable {ι k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : ℤ → Submodule k A} {w : ι → ℤ}
local notation "S" => MvPolynomial ι k
variable {I : Ideal (MvPolynomial ι k)}


lemma even_weight (he : ∀ i, Even (w i)) (m : ι →₀ ℕ) : Even (Finsupp.weight w m) := by
  choose v hv using he
  rw [Finsupp.weight_apply,Finsupp.sum]
  refine ⟨∑ i ∈ m.support, m i • v i,?_⟩
  simp only [hv,smul_add,Finset.sum_add_distrib]

lemma piece_odd (he : ∀ i, Even (w i)) (I : Ideal S) (d : ℤ) (ho : Odd d) :
    piece w I d = ⊥ := by
  rw [Hilbert.span]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  exact ((Int.not_even_iff_odd.mpr ho) (m.property ▸ even_weight he m.val)).elim

theorem odd_vanish [FiniteDimensional k A] (_hw : ∀ i, 0 < w i) (he : ∀ i, Even (w i))
    (hd : ∀ d, finrank k (V d) = Hilbert.dim w I d) : ∀ i, Odd i → V i = ⊥ := by
  intro i hi
  apply Submodule.finrank_eq_zero.mp
  rw [hd,Hilbert.dim,piece_odd he _ _ hi]
  simp

end Monodromy.Pure
