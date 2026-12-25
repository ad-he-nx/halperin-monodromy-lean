module

public import ArbitraryMonodromy.Presentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-!
Strict support for radical generators (§2). Expand a polynomial in the
unused variables. The coefficients of a radical element still lie in
the radical, since a polynomial is nilpotent precisely when all of its
coefficients are nilpotent. No assumption of a reduced quotient is made.
-/

noncomputable section
namespace Monodromy.Radicals
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {l : List (MvPolynomial ι k)}

def used (l : List S) : Set ι := {i | ∃ a ∈ l, i ∈ a.vars}

open scoped Classical in
def project (s : Set ι) : S →+* S :=
  eval₂Hom C fun i => if i ∈ s then X i else 0

open scoped Classical in
def expand (s : Set ι) : S →+* MvPolynomial ι S :=
  eval₂Hom (C.comp C) fun i => if i ∈ s then C (X i) else X i

lemma recover (s : Set ι) (f : S) : eval X (expand s f) = f := by
  classical
  have H : (eval X).comp (expand (k := k) s) = RingHom.id S := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [expand]
    · intro i
      by_cases hi : i ∈ s <;> simp [expand, hi]
  exact DFunLike.congr_fun H f

lemma fixed (s : Set ι) (f : S) (m : ι →₀ ℕ) :
    project s ((expand s f).coeff m) = (expand s f).coeff m := by
  classical
  have H : (MvPolynomial.map (project s)).comp (expand (k := k) s) = expand s := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [expand, project]
    · intro i
      by_cases hi : i ∈ s <;> simp [expand, project, hi]
  rw [← coeff_map]
  exact congrArg (fun z : MvPolynomial ι S => z.coeff m) (DFunLike.congr_fun H f)

lemma unused {s : Set ι} {i : ι} (hi : i ∉ s) (f : S) : pderiv i (project s f) = 0 := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp [project]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a j ha =>
    have H : pderiv i (project s (X j : S)) = 0 := by
      by_cases hj : j ∈ s
      · have ne : j ≠ i := fun e => hi (e ▸ hj)
        rw [project, eval₂Hom_X', ite_eq_left hj, pderiv_X_of_ne ne]
      · simp [project, hj]
    rw [map_mul, pderiv_mul, ha, H, zero_mul, mul_zero, add_zero]

lemma expand_eq {f : S} (hf : f ∈ l) : expand (used l) f = C f := by
  classical
  apply hom_congr_vars _ _ rfl
  · ext a : 1
    simp [expand]
  · intro i hi _
    have H : i ∈ used l := ⟨f, hf, hi⟩
    simp [expand, H]

lemma radical_coeff {f : S} (hf : f ∈ (Ideal.ofList l).radical) (m : ι →₀ ℕ) :
    (expand (used l) f).coeff m ∈ (Ideal.ofList l).radical := by
  let I := Ideal.ofList l
  let φ := (MvPolynomial.map (σ := ι) (Ideal.Quotient.mk I)).comp (expand (used l))
  have sub : I ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    intro g hg
    change g ∈ RingHom.ker φ
    rw [RingHom.mem_ker, RingHom.comp_apply, expand_eq hg, map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg), map_zero]
  have nil : IsNilpotent (φ f) := by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [← map_pow]; exact sub hn⟩
  have H := MvPolynomial.isNilpotent_iff.mp nil m
  rw [RingHom.comp_apply, coeff_map] at H
  obtain ⟨n, hn⟩ := H
  exact ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_pow]; exact hn)⟩

def candidates (l : List S) : Set S :=
  {f | f ∈ (Ideal.ofList l).radical ∧ project (used l) f = f}

lemma generate (l : List S) : Ideal.span (candidates l) = (Ideal.ofList l).radical := by
  refine le_antisymm (Ideal.span_le.mpr (fun _ hx => hx.1)) ?_
  intro f hf
  rw [← recover (used l) f, as_sum (expand (used l) f), map_sum]
  apply Ideal.sum_mem
  intro m _
  rw [eval_monomial]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨radical_coeff hf m, fixed _ _ _⟩)

theorem supported [Finite ι] (l : List S) :
    ∃ G : Set S, G.Finite ∧ Ideal.span G = (Ideal.ofList l).radical ∧
      ∀ a ∈ G, ∀ i, pderiv i a ≠ 0 → i ∈ used l := by
  have fg := IsNoetherian.noetherian (Ideal.span (candidates l))
  obtain ⟨s, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  refine ⟨s, s.finite_toSet, eq.symm.trans (generate l), ?_⟩
  intro a ha i hi
  by_contra hn
  exact hi (by rw [← (sub ha).2, unused hn])

end Monodromy.Radicals
