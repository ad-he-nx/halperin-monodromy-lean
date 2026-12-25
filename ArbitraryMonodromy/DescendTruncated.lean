module

public import ArbitraryMonodromy.ProjectiveSpace
public import ArbitraryMonodromy.PurePieces

@[expose] public section

/-! The homogeneous pieces of k[t]/(t^p), for one variable of
arbitrary positive weight. -/

noncomputable section
namespace Monodromy.Singular.Fib.Truncated
open MvPolynomial Module
universe u v
variable (ι : Type u)
abbrev index [Unique ι] : ι := default
abbrev weight (d : ℕ) : ι → ℤ := fun _ => d
abbrev ideal (k : Type u) [Field k] (p : ℕ) := Powers.ideal k (fun _ : ι => p)
abbrev Algebra (k : Type u) [Field k] (p : ℕ) :=
  MvPolynomial ι k ⧸ ideal ι k p
abbrev component (k : Type u) [Field k] (p d i : ℕ) := piece (weight ι d) (ideal ι k p) i
variable [Unique ι] [Fintype ι]

def gen (k : Type u) [Field k] (p : ℕ) : Algebra ι k p :=
  Ideal.Quotient.mk _ (X (index ι))
variable {k : Type u} [Field k] {p d i m : ℕ}

omit [Unique ι] [Fintype ι] in
lemma positive (hd : 0 < d) (x : ι) : 0 < weight ι d x :=
  Int.natCast_pos.mpr hd

omit [Unique ι] in
lemma graded (k : Type u) [Field k] (hp : 1 < p) (hd : 0 < d) :
    GradedIdeal (weight ι d) (ideal ι k p) := by
  obtain ⟨_,_,_,P⟩ := Powers.presentation k (positive ι hd) (n := fun _ : ι => p) (fun _ => hp)
  exact P.graded

lemma dim (k : Type u) [Field k] (p : ℕ) : finrank k (Algebra ι k p) = p := by
  rw [Powers.dimension]
  simp

omit [Fintype ι] in
lemma pow_mem (k : Type u) [Field k] (p d i : ℕ) :
    (gen ι k p)^i ∈ component ι k p d (i*d) := by
  refine mem_piece.mpr ⟨(X (index ι))^i,?_,map_pow _ _ _⟩
  have H := (isWeightedHomogeneous_X k (weight ι d) (index ι)).pow i
  rw [nsmul_eq_mul] at H
  rw [Nat.cast_mul]
  exact H

omit [Fintype ι] in
lemma single_index (m : ι →₀ ℕ) : m = Finsupp.single (index ι) (m (index ι)) := by
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i (index ι),Finsupp.single_eq_same]

omit [Fintype ι] in
lemma pow_ne (k : Type u) [Field k] (h : i < p) : (gen ι k p)^i ≠ 0 := by
  unfold gen
  rw [← map_pow,X_pow_eq_monomial]
  intro hz
  obtain ⟨j,hj⟩ := Powers.mem.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    (Finsupp.single (index ι) i) (mem_support_iff.mpr (by simp))
  rw [Subsingleton.elim j (index ι),Finsupp.single_eq_same] at hj
  exact h.not_ge hj

omit [Fintype ι] in
lemma pow_top (k : Type u) [Field k] (p : ℕ) : (gen ι k p)^p = 0 := by
  unfold gen
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Powers.generator _ _ (index ι))

omit [Fintype ι] in
lemma monomial_degree {f : MvPolynomial ι k}
    (h : IsWeightedHomogeneous (weight ι d) f m) (a : ι →₀ ℕ) (ha : f.coeff a ≠ 0) :
    a (index ι) * d = m := by
  have e := h ha
  rw [single_index ι a,Finsupp.weight_single,nsmul_eq_mul] at e
  exact Int.ofNat_injective (by change ((a (index ι) * d : ℕ) : ℤ) = ↑m; rw [Nat.cast_mul]; exact e)

omit [Fintype ι] in
lemma vanish (k : Type u) [Field k] (h : ∀ i, i < p → i*d ≠ m) :
    component ι k p d m = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_piece.mp hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Powers.mem.mpr
  intro a ha
  exact ⟨(index ι),le_of_not_gt fun lt => h _ lt (monomial_degree ι hf a (mem_support_iff.mp ha))⟩

omit [Fintype ι] in
lemma scalar (hd : 0 < d) (x : component ι k p d (i*d)) :
    ∃ c : k, x.val = c • (gen ι k p)^i := by
  obtain ⟨f,hf,he⟩ := mem_piece.mp x.property
  let a := Finsupp.single (index ι) i
  have hm (m : ι →₀ ℕ) (h : f.coeff m ≠ 0) : m = a :=
    (single_index ι m).trans (congrArg (Finsupp.single (index ι)) (Nat.eq_of_mul_eq_mul_right hd
      (monomial_degree ι hf m h)))
  have eq : f = f.coeff a • (X (index ι))^i := by
    ext m
    by_cases h : a = m
    · subst m
      simp [a,X_pow_eq_monomial,smul_monomial,coeff_monomial]
    · have h0 : f.coeff m = 0 := by_contra fun hn => h (hm m hn).symm
      simp [h0,X_pow_eq_monomial,smul_monomial,coeff_monomial,
        show m ≠ Finsupp.single (index ι) i from Ne.symm h]
  refine ⟨f.coeff a,?_⟩
  change x.val = f.coeff a • (Ideal.Quotient.mkₐ k (ideal ι k p) (X (index ι)))^i
  rw [← map_pow,← map_smul,← eq]
  exact he.symm

def oneDim (k : Type u) [Field k] (h : i < p) (hd : 0 < d) :
    k ≃ₗ[k] component ι k p d (i*d) :=
  LinearEquiv.ofBijective ((LinearMap.id : k →ₗ[k] k).smulRight (⟨(gen ι k p)^i,pow_mem ι _ _ _ _⟩ : component ι k p d (i*d)))
    ⟨(injective_iff_map_eq_zero _).mpr fun c hc =>
       (smul_eq_zero.mp (show c • (gen ι k p)^i = 0 from congrArg Subtype.val hc)).resolve_right
          (pow_ne ι k h),
     fun x => by
       obtain ⟨c,hc⟩ := scalar ι hd x
       exact ⟨c,Subtype.ext hc.symm⟩⟩

omit [Fintype ι] in
lemma oneDim_val (h : i < p) (hd : 0 < d) (c : k) :
    (oneDim ι k h hd c).val = c • (gen ι k p)^i := rfl

end Monodromy.Singular.Fib.Truncated

