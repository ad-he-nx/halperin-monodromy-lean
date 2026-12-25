module

public import ArbitraryMonodromy.Presentation

@[expose] public section

/-!
The degree-by-degree Hilbert function. All degree pieces of the polynomial
ring and of every quotient are finite dimensional. Negative degrees are
zero. Coefficients in different fields give identical dimensions before
the first equation is imposed.
-/

noncomputable section
namespace Monodromy.Hilbert
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {d : ℤ}

abbrev Monomials (w : ι → ℤ) (d : ℤ) := {m : ι →₀ ℕ // Finsupp.weight w m = d}

lemma finite_monomials [Finite ι] (hw : ∀ i, 0 < w i) (d : ℤ) : Finite (Monomials w d) := by
  let v := fun i => (w i).toNat
  have hn : ∀ i, v i ≠ 0 := by intro i; unfold v; have := hw i; omega
  have e (m : ι →₀ ℕ) : (Finsupp.weight v m : ℤ) = Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [v, Int.toNat_of_nonneg (hw i).le]
  apply Set.Finite.to_subtype (s := {m : ι →₀ ℕ | Finsupp.weight w m = d})
  apply (Finsupp.finite_of_nat_weight_eq v hn d.toNat).subset
  intro m hm
  change Finsupp.weight w m = d at hm
  change Finsupp.weight v m = d.toNat
  rw [← hm, ← e, Int.toNat_natCast]

def baseMonomial (I : Ideal S) (m : Monomials w d) : S ⧸ I :=
  Ideal.Quotient.mk I (monomial m.val 1)

lemma span (w : ι → ℤ) (I : Ideal S) (d : ℤ) :
    piece w I d = Submodule.span k (Set.range (baseMonomial (w := w) (d := d) I)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.mp hx
    rw [as_sum f, map_sum]
    apply Submodule.sum_mem
    intro m hm
    let a : Monomials w d := ⟨m, hf (mem_support_iff.mp hm)⟩
    have H : baseMonomial I a ∈ Submodule.span k (Set.range
        (baseMonomial (w := w) (d := d) I)) := Submodule.subset_span ⟨a, rfl⟩
    have e : Ideal.Quotient.mk I (monomial m (f.coeff m)) = f.coeff m • baseMonomial I a := by
      change Ideal.Quotient.mkₐ k I _ = f.coeff m • Ideal.Quotient.mkₐ k I (monomial m 1)
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ _ H
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact mem_piece.mpr ⟨_, isWeightedHomogeneous_monomial w _ 1 m.property, rfl⟩

lemma negative (hw : ∀ i, 0 < w i) (I : Ideal S) (hd : d < 0) : piece w I d = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_piece.mp hx
  have H := component_neg hw hd f
  rw [component, hf.weightedHomogeneousComponent_same] at H
  simp [H]

variable [Finite ι]

lemma finite_piece (hw : ∀ i, 0 < w i) (I : Ideal S) (d : ℤ) :
    FiniteDimensional k (piece w I d) := by
  have := finite_monomials hw d
  rw [span]
  exact Module.Finite.span_of_finite k (Set.finite_range _)

def dim (w : ι → ℤ) (I : Ideal S) (d : ℤ) := finrank k (piece w I d)

lemma dim_bot (k : Type*) [Field k] (hw : ∀ i, 0 < w i) (d : ℤ) :
    dim w (⊥ : Ideal (MvPolynomial ι k)) d = Nat.card (Monomials w d) := by
  classical
  have := finite_monomials hw d
  let := Fintype.ofFinite (Monomials w d)
  let J := (⊥ : Ideal (MvPolynomial ι k))
  rw [dim, span, Nat.card_eq_fintype_card]
  apply finrank_span_eq_card
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  have H : Ideal.Quotient.mkₐ k J (∑ i : Monomials w d, g i • monomial i.val 1) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hg
  have hz : (∑ i : Monomials w d, g i • (monomial i.val 1 : MvPolynomial ι k)) = 0 :=
    Ideal.mem_bot.mp (Ideal.Quotient.eq_zero_iff_mem.mp H)
  have he := congrArg (fun z : MvPolynomial ι k => z.coeff a.val) hz
  simp [smul_monomial, coeff_monomial, ← Subtype.ext_iff] at he
  exact he

end Monodromy.Hilbert
