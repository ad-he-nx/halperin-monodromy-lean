module

public import ArbitraryMonodromy.Division

@[expose] public section

/-!
The conclusion of §4, separated from the construction of the branch data. The list
of equations F is ordered by degree. G takes a list prefix to a set of test polynomials.
It is enough that these sets go from the empty set to the variables and satisfy Lemma 4.
-/

namespace Monodromy
open MvPolynomial
variable {ι k : Type*} [Field k] [Fintype ι]
local notation "S" => MvPolynomial ι k

/-- Conditions on the ordered equations and the supports of the tests.
The number of variables and the number of equations need not be identified here. -/
structure Setup (w : ι → ℤ) (F : List S) (deg : S → ℤ) (G : List S → Set S) : Prop where
  positive : ∀ i, 0 < w i
  regular : RingTheory.Sequence.IsWeaklyRegular S F
  degrees : ∀ a ∈ F, 0 < deg a ∧ IsWeightedHomogeneous w a (deg a)
  sorted : ∀ l h r, F = l ++ h :: r → ∀ a ∈ r, deg h ≤ deg a
  strict : ∀ h ∈ F, Below w (deg h) h
  tests : ∀ l h r, F = l ++ h :: r → ∀ a ∈ G l, Below w (deg h) a
  initial : G [] = ∅
  terminal : ∀ i, X i ∈ G F

/-- The ordered system (1) of §2. -/
def Ordered (F : List S) (Y : ι → S) : Prop :=
  ∀ l h r, F = l ++ h :: r → row 1 h Y ∈ Ideal.ofList l

def BranchFamily (F : List S) (G : List S → Set S) (q : ℕ) : Prop :=
  ∀ l h r, F = l ++ h :: r → BranchStep q (Ideal.ofList l) h (G l) (G (l ++ [h]))

variable {w : ι → ℤ} {F : List (MvPolynomial ι k)}
    {deg : MvPolynomial ι k → ℤ} {G : List (MvPolynomial ι k) → Set (MvPolynomial ι k)}
    {Y : ι → MvPolynomial ι k} {s : ℤ}

omit [Fintype ι] in
lemma append_eq_cut (l : List S) (h : S) :
    Ideal.ofList (l ++ [h]) = cut (Ideal.ofList l) h := by
  rw [Ideal.ofList_append, Ideal.ofList_singleton, sup_comm, cut]

lemma Ordered.stable (ord : Ordered F Y) (h : S) (hh : h ∈ F) :
    row 1 h Y ∈ Ideal.ofList F := by
  obtain ⟨l, r, e⟩ := List.append_of_mem hh
  have H := ord l h r e
  rw [e, Ideal.ofList_append]
  exact Ideal.mem_sup_left H

/-- The induction on the number of remaining equations. -/
theorem no_column (A : Setup w F deg G) {q : ℕ} (hq : 0 < q)
    (branch : BranchFamily F G q)
    (ord : ∀ l h r, F = l ++ h :: r → row q h (fun i => Y i ^ q) ∈ Ideal.ofList l)
    (l r : List S) (eq : F = l ++ r) (gr : GradedIdeal w (Ideal.ofList l))
    (reg : RegularTail (Ideal.ofList l) r) (ρ : ℤ) (V : ι → S)
    (v : Column w q Y (Ideal.ofList l) r (G l) ρ V) : False := by
  induction r generalizing l ρ V with
  | nil =>
    rw [List.append_nil] at eq
    subst l
    obtain ⟨i, hi⟩ := v.survives
    rw [thick_nil] at hi
    apply hi
    simpa only [row_var hq] using v.strong (X i) (A.terminal i)
  | cons h r ih =>
    have hm : h ∈ F := by simp [eq]
    obtain ⟨hd, hh⟩ := A.degrees h hm
    have hfs : ∀ a ∈ r, ∃ e, deg h ≤ e ∧ IsWeightedHomogeneous w a e := by
      intro a ha
      exact ⟨deg a, A.sorted l h r eq a ha, (A.degrees a (by simp [eq, ha])).2⟩
    obtain ⟨ρ', W, v'⟩ := v.advance A.positive hq gr reg hd hh hfs
      (A.strict h hm) (A.tests l h r eq) (ord l h r eq) (branch l h r eq)
    apply ih (l ++ [h]) (by simp [eq]) _ _ ρ' W
    · rwa [append_eq_cut]
    · rw [append_eq_cut]; exact gr.cut hh
    · rw [append_eq_cut]; exact reg.2

/-- §4 in full, conditional on the branch lemma and the ordered presentation.
Every image Yᵢ already belongs to the defining ideal. -/
theorem ordered_vanish (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    (A : Setup w F deg G) (branch : BranchFamily F G (p ^ n))
    (ord : Ordered F Y) (hs : 0 ≤ s)
    (hy : ∀ i, IsWeightedHomogeneous w (Y i) (w i - s)) :
    ∀ i, Y i ∈ Ideal.ofList F := by
  let q := p ^ n
  have hq : 0 < q := pow_pos (expChar_pos k p) n
  intro i
  by_contra hn
  have hordered : ∀ l h r, F = l ++ h :: r →
      row q h (fun j => Y j ^ q) ∈ Ideal.ofList l := by
    intro l h r e
    rw [row_frobenius p n]
    exact (Ideal.ofList l).pow_mem_of_mem (ord l h r e) _ hq
  apply no_column A hq branch hordered [] F rfl (by rw [Ideal.ofList_nil]; exact graded_bot w)
      (by rw [Ideal.ofList_nil]; exact RegularTail.of_weak A.regular)
      (q * s) (fun j => Y j ^ q)
  rw [Ideal.ofList_nil]
  constructor
  · exact mul_nonneg (by omega) hs
  · intro j
    rw [← mul_sub, ← nsmul_eq_mul]
    exact (hy j).pow q
  · exact ⟨i, fun h => hn (power_reflect p n F (Y i) h)⟩
  · intro h hh
    rw [row_frobenius p n]
    exact power_mem p n (ord.stable h hh)
  · simp [A.initial]
  · exact fun _ _ => rfl

end Monodromy
