module

public import ArbitraryMonodromy.Powers

@[expose] public section

/-! The standard monomial basis and the precise dimension of the quotient
by powers of the variables. This also covers the empty family. -/

noncomputable section
namespace Monodromy.Powers
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {n : ι → ℕ}

abbrev Box (n : ι → ℕ) := {m : ι →₀ ℕ // ∀ i, m i < n i}

def boxEquiv [Finite ι] (n : ι → ℕ) : Box n ≃ (∀ i, Fin (n i)) where
  toFun m i := ⟨m.val i, m.property i⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val), fun i => (v i).isLt⟩
  left_inv m := by ext; rfl
  right_inv v := by ext; rfl

instance boxFinite [Finite ι] : Finite (Box n) := Finite.of_equiv _ (boxEquiv n).symm

def basisVec (k : Type*) [Field k] (m : Box n) :
    MvPolynomial ι k ⧸ ideal k n := Ideal.Quotient.mk _ (monomial m.val 1)

lemma span (k : Type*) [Field k] (n : ι → ℕ) :
    Submodule.span k (Set.range (basisVec k (n := n))) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [as_sum f, map_sum]
  apply Submodule.sum_mem
  intro m _
  by_cases hm : ∀ i, m i < n i
  · have H : Ideal.Quotient.mk (ideal k n) (monomial m (f.coeff m)) =
        f.coeff m • basisVec k (⟨m, hm⟩ : Box n) := by
      change Ideal.Quotient.mkₐ k (ideal k n) _ =
        f.coeff m • Ideal.Quotient.mkₐ k (ideal k n) (monomial m 1)
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [H]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have H : monomial m (f.coeff m) ∈ ideal k n := by
      obtain ⟨a, ha⟩ := (show (X i : MvPolynomial ι k) ^ n i ∣ monomial m (f.coeff m) by
        obtain ⟨a, ha⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hi)
        refine ⟨monomial a (f.coeff m), ?_⟩
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, ← ha])
      rw [ha]
      exact Ideal.mul_mem_right _ _ (generator k n i)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr H]
    exact Submodule.zero_mem _

variable [Fintype ι]

lemma independent (k : Type*) [Field k] (n : ι → ℕ) :
    LinearIndependent k (basisVec k (n := n)) := by
  classical
  let := Fintype.ofFinite (Box n)
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  let f : MvPolynomial ι k := ∑ m : Box n, g m • monomial m.val 1
  have H : Ideal.Quotient.mkₐ k (ideal k n) f = 0 := by
    simp only [f, map_sum, map_smul]
    exact hg
  have hz : f.coeff a.val = 0 := by
    by_contra hn
    obtain ⟨i, hi⟩ := mem.mp (Ideal.Quotient.eq_zero_iff_mem.mp H) _ (mem_support_iff.mpr hn)
    exact (a.property i).not_ge hi
  simpa [f, smul_monomial, coeff_monomial, ← Subtype.ext_iff] using hz

def basis (k : Type*) [Field k] (n : ι → ℕ) : Basis (Box n) k (MvPolynomial ι k ⧸ ideal k n) :=
  Basis.mk (independent k n) (span k n).ge

lemma finite_dimensional (k : Type*) [Field k] (n : ι → ℕ) :
    FiniteDimensional k (MvPolynomial ι k ⧸ ideal k n) :=
  Module.Finite.of_basis (basis k n)

theorem dimension (k : Type*) [Field k] (n : ι → ℕ) :
    finrank k (MvPolynomial ι k ⧸ ideal k n) = ∏ i, n i := by
  classical
  let := Fintype.ofFinite (Box n)
  rw [finrank_eq_card_basis (basis k n), Fintype.card_congr (boxEquiv n), Fintype.card_pi]
  simp

end Monodromy.Powers
