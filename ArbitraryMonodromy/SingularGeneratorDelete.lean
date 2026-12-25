module

public import ArbitraryMonodromy.SingularGeneratorPolynomial

@[expose] public section

/-! Deleting the generators of a finite free presentation in increasing
degree. Even generators cut the polynomial projection by one variable.
Odd generators give exact sequences satisfying word minimality. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
open Sullivan MvPolynomial
variable {k : Type} [Field k] [CharZero k] {A : DGA k} {ι : Type} [Finite ι] {t : ι → ℕ}
    {P : A.Presentation t}
variable {I J : Ideal (MvPolynomial {b : ι // Even (t b)} k)} {S : Set ι} (p : P.PolynomialProjection I)

omit [CharZero k] [Finite ι] in
lemma removed_more {a : ι} (ha : Even (t a)) (h : Removed S J) :
    Removed (S \ {a}) (cut J (X ⟨a,ha⟩)) := by
  intro b hb he
  by_cases e : b = a
  · subst b
    exact mem_cut _ _
  exact (le_cut _ _) (h b (fun h' => hb ⟨h',e⟩) he)

omit [CharZero k] [Finite ι] in
lemma removed_odd {a : ι} (ha : Odd (t a)) (h : Removed S J) :
    Removed (S \ {a}) J := by
  intro b hb he
  by_cases e : b = a
  · subst b
    exact False.elim ((Nat.not_even_iff_odd.mpr ha) he)
  exact h b (fun h' => hb ⟨h',e⟩) he

include p in
theorem delete_set (hm : A.MinimalDifferential) (S : Set ι) (hs : After t S)
    (J : Ideal (MvPolynomial {b : ι // Even (t b)} k)) (ij : I ≤ J) (h : Removed S J) : Deletion (P.complex hm S hs) J := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := (Set.toFinite S).toFinset.exists_min_image t
      ((Set.toFinite S).toFinset_nonempty.mpr hn)
    have ha' := (Set.toFinite S).mem_toFinset.mp ha
    have least : ∀ b ∈ S, t a ≤ t b := fun b hb => hmin b ((Set.toFinite S).mem_toFinset.mpr hb)
    have hpos : (1:ℤ) < t a := by have := P.positive a; omega
    rcases Nat.even_or_odd (t a) with he|ho
    · exact .even (P.evenStep hm hs ha' least he) hpos he.natCast
        (p.polynomialPart hm hs ha' least he ij h)
        (delete_set hm (S \ {a}) (after hs least) _ (ij.trans (le_cut J _)) (removed_more he h))
    obtain ⟨d,hd⟩ := (Set.finite_range t).bddAbove
    exact .odd (P.oddStep hm hs ha' least ho) hpos ho.natCast
      (P.odd_minimal hm hs d (fun b => hd (Set.mem_range_self b)) ha' least ho)
      (delete_set hm (S \ {a}) (after hs least) J ij (removed_odd ho h))
  exact .done (fun b => h b.val (fun hb => hn ⟨b.val,hb⟩) b.property)
termination_by S.ncard
decreasing_by all_goals exact Set.ncard_sdiff_singleton_lt_of_mem ha'

omit [Finite ι] in
lemma after_all (t : ι → ℕ) : After t Set.univ := fun _ h => False.elim (h trivial)

include p in
theorem delete_all (hm : A.MinimalDifferential) :
    Deletion (P.complex hm Set.univ (after_all t)) I :=
  delete_set p hm _ _ _ le_rfl (fun _ h => False.elim (h trivial))

end Monodromy.PL.DGA.Presentation
