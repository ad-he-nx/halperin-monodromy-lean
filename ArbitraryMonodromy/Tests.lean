module

public import ArbitraryMonodromy.Radicals
public import ArbitraryMonodromy.Symmetry
public import ArbitraryMonodromy.Geometry

@[expose] public section

/-! The finite test sets in the polynomial induction are constructed from
the presentation. They generate the radicals and obey the required strict
inequality at every proper prefix. -/

namespace Monodromy
open MvPolynomial Hilbert Radicals
variable {ι k : Type*} [Field k] [Fintype ι]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

namespace Presentation

omit [Fintype ι] in
lemma irrelevant (P : Presentation w I F) : I ≤ idealOfVars ι k := by
  rw [← P.ideal]
  apply Ideal.span_le.mpr
  intro f hf
  change f ∈ Ideal.span (Set.range X)
  rw [← Set.image_univ, mem_ideal_span_X_image]
  intro a ha
  have hn : a ≠ 0 := by
    intro e
    have H := P.sorted.homogeneous f hf (mem_support_iff.mp ha)
    rw [e, map_zero] at H
    have := P.sorted.lower f hf
    omega
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
  exact ⟨i, Set.mem_univ _, hi⟩

variable [FiniteDimensional k (MvPolynomial ι k ⧸ I)]

omit [Fintype ι] in
lemma power_mem (P : Presentation w I F) : ∃ n : ℕ, ∀ i, (X i : S) ^ n ∈ I := by
  obtain ⟨t, ht⟩ := P.bounded
  let n := t.toNat + 1
  refine ⟨n, fun i => ?_⟩
  have h : t < n • w i := by
    have hi : 1 ≤ w i := P.positive i
    have H := mul_le_mul_of_nonneg_left hi (show (0 : ℤ) ≤ n by omega)
    rw [nsmul_eq_mul]
    omega
  have hz := ht _ h
  rw [series, dim, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hz
  have H : Ideal.Quotient.mk I (X i ^ n) ∈ piece w I (n • w i) :=
    mem_piece.mpr ⟨_, (isWeightedHomogeneous_X _ _ _).pow n, rfl⟩
  rwa [hz, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at H

omit [Fintype ι] in
lemma radical (P : Presentation w I F) : I.radical = idealOfVars ι k := by
  have h := Ideal.radical_mono P.irrelevant
  rw [Ideal.radical_eq_iff.mpr (isPrime_idealOfVars ι k).isRadical] at h
  refine le_antisymm h (Ideal.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := P.power_mem
  exact ⟨n, hn i⟩

theorem tests (P : Presentation w I F) :
    ∃ G : List S → Set S, G [] = ∅ ∧ (∀ i, X i ∈ G F) ∧
      (∀ l h r, F = l ++ h :: r → ∀ a ∈ G l, Below w (wt w h) a) ∧
      (∀ l, (G l).Finite ∧ Ideal.span (G l) = (Ideal.ofList l).radical) := by
  classical
  choose T fin eq light using (supported : ∀ l : List S, _)
  let G := fun l => if l = [] then ∅ else if l = F then Set.range X else T l
  refine ⟨G, by simp [G], ?_, ?_, ?_⟩
  · intro i
    have ne : F ≠ [] := by
      intro he
      have hh : (X i : S) ∈ I.radical := by
        rw [P.radical]
        exact Ideal.subset_span ⟨i, rfl⟩
      rw [← P.ideal, he, Ideal.ofList_nil, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hh
      exact X_ne_zero i hh
    simp [G, ne]
  · intro l h r e a ha i hi
    have hne : l ≠ F := by
      have H := congrArg List.length e
      simp only [List.length_append, List.length_cons] at H
      exact fun he => by rw [he] at H; omega
    by_cases hz : l = []
    · simp [G, hz] at ha
    rw [show G l = T l from by simp [G, hz, hne]] at ha
    obtain ⟨f, hf, hv⟩ := light l a ha i hi
    obtain ⟨m, hm, him⟩ := (mem_vars_iff_mem_support _).mp hv
    have hF : f ∈ F := by simp [e, hf]
    have hI : f ∈ I := by rw [← P.ideal]; exact Ideal.subset_span hF
    have hp := P.sorted.order
    rw [e, List.pairwise_append] at hp
    exact (P.minimal.lighter P.positive hI (P.sorted.homogeneous _ hF) hm him).trans_le
      (hp.2.2 _ hf h (by simp))
  · intro l
    by_cases hz : l = []
    · simp [G, hz, Ideal.radical_bot_of_isReduced]
    by_cases h : l = F
    · subst l
      rw [show G F = Set.range X from by simp [G, hz], P.ideal, P.radical]
      exact ⟨Set.finite_range _, rfl⟩
    · simpa only [G, ite_eq_right hz, ite_eq_right h] using And.intro (fin l) (eq l)

end Presentation

/-- It suffices to handle a generic point for one equation, with any
finite set of generators of the preceding radical. -/
def Stages (p : ℕ) (F : List S) : Prop :=
  ∀ l h r, F = l ++ h :: r → ∀ G G' : Set S,
    G.Finite → Ideal.span G = (Ideal.ofList l).radical →
    G'.Finite → Ideal.span G' = (cut (Ideal.ofList l) h).radical →
    GeometricStage p (Ideal.ofList l) h G G'

theorem Presentation.rows [FiniteDimensional k (S ⧸ I)] {p : ℕ} [CharP k p]
    (P : Presentation w I F) (hp : 1 < p) (geo : Stages p F) : HasLocalRows w F p := by
  obtain ⟨G, init, term, test, gen⟩ := P.tests
  refine ⟨G, init, term, test, localRows_of_geometry hp ?_⟩
  intro l h r e
  apply geo l h r e _ _ (gen l).1 (gen l).2 (gen _).1
  rw [(gen _).2, append_eq_cut]

end Monodromy
