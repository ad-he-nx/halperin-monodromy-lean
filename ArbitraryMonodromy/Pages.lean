module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.RepresentationTheory.Rep.Basic

@[expose] public section

/-! Families of mathlib cohomological spectral sequences. The natural number n
indexes the page r = n + 2. Bidegrees themselves are integers. -/

noncomputable section
namespace Monodromy.Pages
open CategoryTheory CategoryTheory.Limits
universe u v w
variable {k : Type u} [Field k] {C : Type v}

abbrev Family (k : Type u) [Field k] (C : Type v) :=
  C → E₂CohomologicalSpectralSequence (ModuleCat.{w} k)

variable (E : Family.{u,v,w} k C)

def number (n : ℕ) : ℤ := n + 2

lemma ge_two (n : ℕ) : 2 ≤ number n := by unfold number; omega

abbrev term (n : ℕ) (M : C) (a i : ℤ) :=
  ((E M).page (number n) (ge_two n)).X (a, i)

abbrev target (n : ℕ) (M : C) (a i : ℤ) :=
  term E n M (a + number n) (i + (1 - number n))

def d (n : ℕ) (M : C) (a i : ℤ) :
    term E n M a i →ₗ[k] target E n M a i :=
  (((E M).page (number n) (ge_two n)).d (a, i) (a + number n, i + (1 - number n))).hom

/-- All coefficients at once, required for induction with dual local systems. -/
def Quiet (n : ℕ) : Prop := ∀ M a i, d E n M a i = 0

def Collapse : Prop :=
  ∀ (M : C) (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ), ((E M).page r hr).d x y = 0

/-- Only the E₂ page is required to have this support. -/
def EvenRows : Prop :=
  ∀ M a i, i < 0 ∨ Odd i → IsZero (term E 0 M a i)

variable {E}

/-- A zero slot on E₂ stays zero since the next page is the homology of this one. -/
lemma propagate {M : C} {a i : ℤ} (h : IsZero (term E 0 M a i)) (n : ℕ) :
    IsZero (term E n M a i) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e := (E M).iso (number n) (number (n + 1)) (a, i)
      (by unfold number; omega) (ge_two n)
    exact e.isZero_iff.mp
      (ShortComplex.isZero_homology_of_isZero_X₂
        (((E M).page (number n) (ge_two n)).sc (a, i)) ih)

lemma horizontal (h : EvenRows E) (n : ℕ) (M : C) (a : ℤ) :
    d E n M a 0 = 0 := by
  have ht : IsZero (target E n M a 0) :=
    propagate (h M _ _ (Or.inl (by unfold number; omega))) n
  exact DFunLike.ext _ _ fun _ => (ModuleCat.isZero_iff_subsingleton.mp ht).elim _ _

lemma parity (h : EvenRows E) (n : ℕ) (hn : Even (number n)) : Quiet E n := by
  intro M a i
  rcases Int.even_or_odd i with hi | hi
  · have ho : Odd (i + (1 - number n)) := by
      rw [Int.even_iff] at hi hn
      rw [Int.odd_iff]; omega
    have ht : IsZero (target E n M a i) := propagate (h M _ _ (.inr ho)) n
    exact DFunLike.ext _ _ fun _ => (ModuleCat.isZero_iff_subsingleton.mp ht).elim _ _
  · have hs := ModuleCat.isZero_iff_subsingleton.mp (propagate (h M a i (.inr hi)) n)
    apply DFunLike.ext
    intro x
    rw [hs.elim x 0, map_zero, map_zero]

theorem collapse_of_quiet (hq : ∀ n, Quiet E n) : Collapse E := by
  intro M r hr x y
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, r = number n := ⟨(r - 2).toNat, by unfold number; omega⟩
  by_cases rel : (ComplexShape.up' (number n, 1 - number n)).Rel x y
  · rw [ComplexShape.up'_Rel] at rel
    subst y
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_zero]
    exact hq n M x.1 x.2
  · exact ((E M).page _ hr).shape x y rel

end Monodromy.Pages
