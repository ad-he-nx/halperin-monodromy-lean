module

public import ArbitraryMonodromy.SingularPowerGenerators

@[expose] public section

/-! Generator counts for rational truncated polynomial cohomology.
The canonical minimal algebra has exactly two homogeneous generators. -/

noncomputable section
namespace Monodromy.Singular.Fib.Truncated.PowersOf
open PL PL.DGA PL.DGA.Minimal Module
variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {d p : ℕ}
    {a : H ℚ Y d} (P : PowersOf a p) (even : Even d)

include P even

omit [SimplyConnectedSpace Y] in
lemma separate : 1 < d ∧ d < p*d-1 := by
  have := P.degree
  obtain ⟨r,hr⟩ := even
  have hs := Nat.mul_le_mul_right d (show 2 ≤ p from P.size)
  omega

theorem distribution : Closed.Distribution (rationalForms Y) (fun _ : Unit => d) [p*d-1] := by
  have he : GradedIso (P.model Unit).grade
      (piece (Closed.weights (fun _ : Unit => d)) (Powers.ideal ℚ (fun _ => p))) := by
    rw [P.model_grade]
    exact GradedIso.refl _
  have h := Closed.power_distribution _ he (fun _ => P.degree) (fun _ => even) (fun _ => P.size)
  have he' : (Finset.univ : Finset Unit).toList = [()] := by simp
  rw [he'] at h
  exact h

theorem count (i : ℕ) :
    FiniteDimensional ℚ (generators (rationalForms Y) i).V ∧
    finrank ℚ (generators (rationalForms Y) i).V =
      if i+2=d ∨ i+2=p*d-1 then 1 else 0 := by
  have h := P.distribution even i
  refine ⟨h.1,?_⟩
  rw [h.2,Closed.unit_multiplicity]
  have := P.separate even
  split_ifs <;> omega

theorem indecomposable_count (i : ℕ) :
    FiniteDimensional ℚ ((minimalForms Y).Q (i+2)) ∧
    finrank ℚ ((minimalForms Y).Q (i+2)) =
      if i+2=d ∨ i+2=p*d-1 then 1 else 0 := by
  have h := P.count even i
  have := h.1
  exact ⟨(indecomposables (rationalForms Y) i).finiteDimensional,
    (indecomposables (rationalForms Y) i).finrank_eq.symm.trans h.2⟩

theorem stops : Stops (rationalForms Y) (p*d-2) := by
  apply (stops_iff _).mpr
  intro i hi
  have h := P.count even i
  have := h.1
  apply (finrank_zero_iff (R:=ℚ)).mp
  have := P.separate even
  rw [h.2,ite_eq_right (by omega)]

theorem finite_generators : Finite (Index (rationalForms Y)) :=
  finite_index _ (P.stops even) (fun i => (P.indecomposable_count even i).1)

theorem exactly_two : Nat.card (Index (rationalForms Y)) = 2 := by
  have sep := P.separate even
  have h (i : ℕ) (e : i+2=d ∨ i+2=p*d-1) :
      Subsingleton (BasisIndex (rationalForms Y) i) ∧ Nonempty (BasisIndex (rationalForms Y) i) := by
    apply Nat.card_eq_one_iff_unique.mp
    rw [← finrank_eq_nat_card_basis (Minimal.basis (rationalForms Y) i),
      (P.count even i).2,ite_eq_left e]
  obtain ⟨hu,⟨u⟩⟩ := h (d-2) (by omega)
  obtain ⟨hv,⟨v⟩⟩ := h (p*d-3) (by omega)
  apply Nat.card_eq_two_iff.mpr
  refine ⟨⟨d-2,u⟩,⟨p*d-3,v⟩,?_,?_⟩
  · intro he
    have := congrArg Sigma.fst he
    change d-2=p*d-3 at this
    omega
  apply Set.eq_univ_of_forall
  rintro ⟨i,z⟩
  by_cases e : i = d-2
  · subst i
    rw [hu.elim z u]
    exact Set.mem_insert _ _
  by_cases e' : i = p*d-3
  · subst i
    rw [hv.elim z v]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have f := (P.count even i).1
  have hz : Subsingleton (generators (rationalForms Y) i).V :=
    (finrank_zero_iff (R:=ℚ)).mp (by rw [(P.count even i).2,ite_eq_right (by omega)])
  exact False.elim ((Minimal.basis (rationalForms Y) i).ne_zero z (hz.elim _ _))

end Monodromy.Singular.Fib.Truncated.PowersOf
