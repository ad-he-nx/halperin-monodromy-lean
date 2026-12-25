module

public import ArbitraryMonodromy.Universal
public import ArbitraryMonodromy.Derivations
public import ArbitraryMonodromy.Branch

@[expose] public section

/-! Composition of the two reductions. These are conditional statements about
given page pairings and presentations. They do not construct Serre spectral sequences. -/

namespace Monodromy
open CategoryTheory MvPolynomial Filter
universe u v z w

variable {k : Type u} [Field k] {C : Type v} {G : Type z} [Group G]
    {E : Pages.Family.{u,v,w} k C}

theorem collapse_of_vanishing {A : Type*} [CommRing A] [Algebra k A]
    (P : GradedAction k G A) (support : Pages.EvenRows E) (pairs : Pages.HasPairings E P.data)
    (vanish : ∀ s, 0 < s → Even s → ∀ D : Derivation k A A,
      D.toLinearMap ∈ P.shifts s → D = 0)
    (split : ∀ s, 0 < s → Even s → Function.Injective (P.data s).defect.hom →
      IsSplitMono (P.data s).defect) : Pages.Collapse E :=
  Pages.collapse support pairs (fun s hs he =>
    split s hs he (P.defect_injective s (vanish s hs he)))

variable {ι : Type*} [Fintype ι]
local notation "S" => MvPolynomial ι k
variable {wt : ι → ℤ} {F : List (MvPolynomial ι k)} {deg : MvPolynomial ι k → ℤ}
    {tests : List (MvPolynomial ι k) → Set (MvPolynomial ι k)}

/-- Start with the ordered polynomial presentation and Lemma 4, end with zero
differentials on all pages for all coefficient indices. -/
theorem collapse_of_branches (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    (setup : Setup wt F deg tests) (branches : BranchFamily F tests (p ^ n))
    (P : GradedAction k G (S ⧸ Ideal.ofList F))
    (grading : P.grade = piece wt (Ideal.ofList F))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E P.data)
    (split : ∀ s, 0 < s → Even s → Function.Injective (P.data s).defect.hom →
      IsSplitMono (P.data s).defect) : Pages.Collapse E := by
  refine collapse_of_vanishing P support pairs ?_ split
  intro s hs _ D hD
  apply negative_derivation_zero p n setup branches hs
  unfold HasShift
  rw [← grading]
  exact hD

/-- A finite acting group of order invertible in k needs no splitting hypothesis. -/
theorem collapse_finite (p n : ℕ) [ExpChar k p] [PerfectRing k p]
    (setup : Setup wt F deg tests) (branches : BranchFamily F tests (p ^ n))
    [Finite G] (hc : (Nat.card G : k) ≠ 0)
    (P : GradedAction k G (S ⧸ Ideal.ofList F))
    (grading : P.grade = piece wt (Ideal.ofList F))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E P.data) :
    Pages.Collapse E :=
  collapse_of_branches p n setup branches P grading support pairs
    (fun s _ _ => split_finite (P.data s).defect hc)

/-- Local geometric inputs may use different rings at different stages. -/
def LocalRows (p : ℕ) (F : List S) (tests : List S → Set S) : Prop :=
  ∀ l h r, F = l ++ h :: r →
    ∃ (T U : Type u) (_ : CommRing T) (_ : CommRing U) (_ : ExpChar T p)
      (D : Chart (Ideal.ofList l) h T U),
      (tests (l ++ [h])).Finite ∧ ∀ b ∈ tests (l ++ [h]), D.Relation (tests l) b

theorem LocalRows.common {p : ℕ} (H : LocalRows p F tests) (hp : 1 < p) :
    ∃ n : ℕ, BranchFamily F tests (p ^ n) := by
  apply Eventually.exists (f := atTop)
  apply eventually_family
  intro l h r eq
  obtain ⟨T, U, _, _, _, D, fin, rel⟩ := H l h r eq
  exact D.eventually_step p hp fin rel

theorem collapse_of_local_rows (p : ℕ) [ExpChar k p] [PerfectRing k p] (hp : 1 < p)
    (setup : Setup wt F deg tests) (rows : LocalRows p F tests)
    [Finite G] (hc : (Nat.card G : k) ≠ 0)
    (P : GradedAction k G (S ⧸ Ideal.ofList F))
    (grading : P.grade = piece wt (Ideal.ofList F))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E P.data) :
    Pages.Collapse E := by
  obtain ⟨n, hn⟩ := rows.common hp
  exact collapse_finite p n setup hn hc P grading support pairs

end Monodromy
