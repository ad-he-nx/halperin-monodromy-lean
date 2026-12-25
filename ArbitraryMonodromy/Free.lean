module

public import ArbitraryMonodromy.Parameters

@[expose] public section

/-!
The graded generation argument in §2. Coefficients in a polynomial
expansion can be chosen homogeneous componentwise. This makes induction
on the degree of the dividend valid when lifting through a regular element.
-/

noncomputable section
namespace Monodromy.Parameters
open Polynomial
variable {ι β k R : Type*} [Field k] [CommRing R] [Fintype β]
local notation "S" => MvPolynomial ι k
variable {p : R →+* MvPolynomial ι k} {b : β → MvPolynomial ι k} {w : ι → ℤ}
    {J : Ideal (MvPolynomial ι k)} {h : MvPolynomial ι k} {e : ℤ}

def Graded (w : ι → ℤ) (p : R →+* S) : Prop :=
  ∀ c d, ∃ a, p a = component w d (p c)

lemma constants (k : Type*) [Field k] (w : ι → ℤ) : Graded w (MvPolynomial.C (R := k)) := by
  intro c d
  have H := MvPolynomial.isWeightedHomogeneous_C w c
  by_cases hd : d = 0
  · subst d
    exact ⟨c, H.weightedHomogeneousComponent_same.symm⟩
  · exact ⟨0, by rw [map_zero, component, H.weightedHomogeneousComponent_ne _ hd]⟩

lemma Graded.extend (g : Graded w p) (hh : MvPolynomial.IsWeightedHomogeneous w h e) :
    Graded w (adjoin p h) := by
  intro f d
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a'+b', by rw [map_add, ha', hb', map_add, map_add]⟩
  | monomial n a =>
    obtain ⟨x, hx⟩ := g a (d - n • e)
    refine ⟨X ^ n * C x, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, adjoin_X, adjoin_C, map_mul,
      adjoin_C, map_pow, adjoin_X, mul_comm (p a), component_mul (hh.pow n), hx]

def Homogeneous (w : ι → ℤ) (b : β → S) : Prop :=
  ∀ i, ∃ d, MvPolynomial.IsWeightedHomogeneous w (b i) d

lemma component_sum (g : Graded w p) (hb : Homogeneous w b) (c : β → R) (d : ℤ) :
    ∃ a : β → R, combine p b a = component w d (combine p b c) := by
  choose t ht using hb
  choose a ha using fun i => g (c i) (d - t i)
  refine ⟨a, ?_⟩
  rw [combine, combine, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (p (c i)), component_mul (ht i), ha, mul_comm]

lemma Free.component_span (H : Free (cut J h) p b)
    (hw : ∀ i, 0 < w i) (gr : GradedIdeal w J) (g : Graded w p) (hb : Homogeneous w b)
    (he : 0 < e) (hh : MvPolynomial.IsWeightedHomogeneous w h e) (d : ℤ)
    (f : S) (hf : MvPolynomial.IsWeightedHomogeneous w f d) :
    ∃ a, f - combine (adjoin p h) b a ∈ J := by
  suffices ∀ n : ℕ, ∀ d : ℤ, d < n → ∀ f : S, MvPolynomial.IsWeightedHomogeneous w f d →
      ∃ a, f - combine (adjoin p h) b a ∈ J from this (d.toNat+1) d (by omega) f hf
  intro n
  induction n with
  | zero =>
    intro d hd f hf
    rw [Nat.cast_zero] at hd
    have H0 := component_neg hw hd f
    rw [component, hf.weightedHomogeneousComponent_same] at H0
    exact ⟨0, by simp [H0, combine]⟩
  | succ n ih =>
    intro d hd f hf
    obtain ⟨c, hc⟩ := H.spans f
    obtain ⟨z, hz⟩ := cut_iff.mp hc
    obtain ⟨c', hc'⟩ := component_sum g hb c d
    have H1 := gr hz d
    rw [map_sub, map_sub, component_mul hh, ← hc', component,
      hf.weightedHomogeneousComponent_same] at H1
    obtain ⟨a, ha⟩ := ih (d-e) (by omega) _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous
      (w := w) _ z)
    refine ⟨(fun i => C (c' i)) + (X : R[X]) • a, ?_⟩
    rw [combine_add, combine_smul, adjoin_X, show combine (adjoin p h) b (fun i => C (c' i)) =
        combine p b c' by simp [combine]]
    convert J.add_mem H1 (J.mul_mem_left h ha) using 1
    rw [component]
    ring

theorem Free.extend (H : Free (cut J h) p b)
    (hw : ∀ i, 0 < w i) (gr : GradedIdeal w J) (g : Graded w p) (hb : Homogeneous w b)
    (he : 0 < e) (hh : MvPolynomial.IsWeightedHomogeneous w h e) (reg : RegularMod J h) :
    Free J (adjoin p h) b := by
  refine ⟨H.lift_independent reg, ?_⟩
  intro f
  induction f using MvPolynomial.induction_on' with
  | monomial m a =>
    exact H.component_span hw gr g hb he hh _ _ (MvPolynomial.isWeightedHomogeneous_monomial
      w m a rfl)
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨c, hc⟩ := hy
    refine ⟨a+c, ?_⟩
    rw [combine_add, add_sub_add_comm]
    exact J.add_mem ha hc

open MvPolynomial Hilbert in
lemma free_constants (sp : Submodule.span k (Set.range (family J b)) = ⊤)
    (li : LinearIndependent k (family J b)) : Free J MvPolynomial.C b := by
  have eq (c : β → k) : Ideal.Quotient.mk J (combine MvPolynomial.C b c) =
      ∑ i, c i • family J b i := by
    rw [combine, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Algebra.smul_def (c i) (family J b i)]
    exact congrArg (· * family J b i) (Ideal.Quotient.mk_algebraMap k J (c i))
  constructor
  · intro c hc
    rw [← Ideal.Quotient.eq_zero_iff_mem, eq] at hc
    exact Fintype.linearIndependent_iff.mp li c hc
  · intro z
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
      (show Ideal.Quotient.mk J z ∈ Submodule.span k (Set.range (family J b)) by rw [sp]; trivial)
    exact ⟨c, Ideal.Quotient.eq.mp ((eq c).trans hc).symm⟩

end Monodromy.Parameters
