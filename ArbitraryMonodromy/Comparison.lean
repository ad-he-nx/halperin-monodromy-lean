module

public import ArbitraryMonodromy.Exact

@[expose] public section

/-!
Comparison of Hilbert functions across two fields. If the original equations
are regular, and the final dimensions do not increase in any degree, the new
equations are regular too. Indeed, at the first discrepancy the dimension
difference is nondecreasing as equations are imposed. At the two ends of the
list it has opposite weak signs, so each intermediate discrepancy is zero.
-/

namespace Monodromy.Hilbert
open MvPolynomial
variable {ι k K : Type*} [Field k] [Field K] [Finite ι]
local notation "S" => MvPolynomial ι k
local notation "S'" => MvPolynomial ι K
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {J : Ideal (MvPolynomial ι K)}
    {F : List (MvPolynomial ι k)} {φ : MvPolynomial ι k → MvPolynomial ι K}

def Matches (w : ι → ℤ) (F : List S) (φ : S → S') : Prop :=
  ∀ x ∈ F, ∃ d : ℤ, 0 < d ∧ IsWeightedHomogeneous w x d ∧ IsWeightedHomogeneous w (φ x) d

def Same (w : ι → ℤ) (I : Ideal S) (J : Ideal S') (F : List S) (φ : S → S') (d : ℤ) :=
  ∀ n : ℕ, dim w (joinList I (F.take n)) d =
    dim w (joinList J ((F.take n).map φ)) d

omit [Finite ι] in
lemma Same.start {d : ℤ} (h : Same w I J F φ d) : dim w I d = dim w J d := by
  simpa using h 0

omit [Finite ι] in
lemma Same.tail {d : ℤ} {x : S} (h : Same w I J (x :: F) φ d) :
    Same w (cut I x) (cut J (φ x)) F φ d := by
  intro n
  simpa only [List.take_succ_cons, List.map_cons, join_cons] using h (n+1)

lemma compare_at (hw : ∀ i, 0 < w i) (gi : GradedIdeal w I) (gj : GradedIdeal w J)
    (matchDeg : Matches w F φ) (reg : RegularTail I F) (d : ℤ)
    (lower : ∀ a < d, Same w I J F φ a) (start : dim w I d ≤ dim w J d)
    (last : dim w (joinList J (F.map φ)) d ≤ dim w (joinList I F) d) :
    Same w I J F φ d := by
  induction F generalizing I J with
  | nil =>
    simp only [List.map_nil, join_nil] at last
    intro n
    simpa using le_antisymm start last
  | cons x F ih =>
    obtain ⟨e, he, hx, hx'⟩ := matchDeg x (by simp)
    have old := (regular_iff hw gi hx).mp reg.1 d
    have new := recurrence hw gj hx' d
    have same := (lower (d-e) (by omega)).start
    have le : dim w (cut I x) d ≤ dim w (cut J (φ x)) d := by omega
    rw [List.map_cons, join_cons, join_cons] at last
    have H := ih (gi.cut hx) (gj.cut hx') (fun a ha => matchDeg a (List.mem_cons_of_mem _ ha))
      reg.2 (fun a ha => (lower a ha).tail) le last
    intro n
    cases n with
    | zero =>
      have := H.start
      simp only [List.take_zero, List.map_nil, join_nil]
      omega
    | succ n => simpa only [List.take_succ_cons, List.map_cons, join_cons] using H n

lemma compare_all (hw : ∀ i, 0 < w i) (matchDeg : Matches w F φ) (reg : RegularTail ⊥ F)
    (last : ∀ d, dim w (Ideal.ofList (F.map φ)) d ≤ dim w (Ideal.ofList F) d) :
    ∀ d, Same w ⊥ ⊥ F φ d := by
  have H (n : ℕ) : ∀ d : ℤ, d < n → Same w ⊥ ⊥ F φ d := by
    induction n with
    | zero =>
      intro d hd i
      rw [Nat.cast_zero] at hd
      unfold dim
      rw [negative hw _ hd, negative hw _ hd, finrank_bot, finrank_bot]
    | succ n ih =>
      intro d hd
      apply compare_at hw (graded_bot _) (graded_bot _) matchDeg reg
      · intro a ha; exact ih a (by omega)
      · rw [dim_bot _ hw, dim_bot _ hw]
      · simpa only [joinList, sup_bot_eq] using last d
  exact fun d => H (d.toNat + 1) d (by omega)

lemma regular_of_same (hw : ∀ i, 0 < w i) (gi : GradedIdeal w I) (gj : GradedIdeal w J)
    (matchDeg : Matches w F φ) (reg : RegularTail I F)
    (same : ∀ d, Same w I J F φ d) : RegularTail J (F.map φ) := by
  induction F generalizing I J with
  | nil => trivial
  | cons x F ih =>
    obtain ⟨e, _, hx, hx'⟩ := matchDeg x (by simp)
    refine ⟨(regular_iff hw gj hx').mpr ?_, ?_⟩
    · intro d
      rw [← (same d).tail.start, ← (same (d-e)).start, ← (same d).start]
      exact (regular_iff hw gi hx).mp reg.1 d
    · exact ih (gi.cut hx) (gj.cut hx') (fun a ha => matchDeg a (List.mem_cons_of_mem _ ha))
        reg.2 (fun d => (same d).tail)

theorem compare (hw : ∀ i, 0 < w i) (matchDeg : Matches w F φ)
    (reg : RingTheory.Sequence.IsWeaklyRegular S F)
    (last : ∀ d, dim w (Ideal.ofList (F.map φ)) d ≤ dim w (Ideal.ofList F) d) :
    RingTheory.Sequence.IsWeaklyRegular S' (F.map φ) ∧
    ∀ d, dim w (Ideal.ofList (F.map φ)) d = dim w (Ideal.ofList F) d := by
  have hr := RegularTail.of_weak reg
  have same := compare_all hw matchDeg hr last
  refine ⟨(regular_of_same hw (graded_bot _) (graded_bot _) matchDeg hr same).weak, ?_⟩
  intro d
  simpa [joinList] using (same d F.length).symm

end Monodromy.Hilbert
