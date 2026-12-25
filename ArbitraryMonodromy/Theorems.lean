module

public import ArbitraryMonodromy.GradedIso
public import ArbitraryMonodromy.Main

@[expose] public section

/-!
The main results for an arbitrary weighted Artinian complete intersection.
Theorem 2 is a theorem on ordinary mathlib derivations. The collapse results
are statements about families of cohomological spectral sequences equipped
with the coefficient pairings of Section 1.
-/

namespace Monodromy
open Module Transfer CategoryTheory
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {s : ℤ} {D : Derivation k A A}
    {G : Type z} [Group G]

/-- Characteristic zero, or a finite field of characteristic greater than
the length. The prime field case is included. -/
def FieldRange (k A : Type*) [Field k] [CommRing A] [Algebra k A] : Prop :=
  CharZero k ∨ ∃ p : ℕ, p.Prime ∧ CharP k p ∧ Finite k ∧ finrank k A < p

/-- Theorem 2, both clauses. A positive s denotes a shift by minus s. -/
theorem theorem_two (H : WeightedCI V) (field : FieldRange k A)
    (shift : Shift V s D.toLinearMap) (cond : 0 < s ∨ s = 0 ∧ IsNilpotent D.toLinearMap) :
    D = 0 := by
  obtain ⟨ι,_,wt,I,F,P,_,⟨e⟩⟩ := H.minimize
  have := H.finite
  have := Module.Finite.equiv e.alg.toLinearEquiv
  apply e.deriv_zero
  have hD : HasShift wt s (e.deriv D) := e.shift shift
  rcases field with hz | ⟨p,hp,_,_,bound⟩
  · have rows := rows_in_finite_fields wt F.length
    rcases cond with pos | ⟨rfl,nil⟩
    · exact P.negative_zero rows pos hD
    · exact P.nilpotent_zero rows (e.deriv_nil nil) hD
  · have : Fact p.Prime := ⟨hp⟩
    rw [e.alg.toLinearEquiv.finrank_eq] at bound
    rcases cond with pos | ⟨rfl,nil⟩
    · exact P.negative p hp.one_lt (P.local_rows bound) pos hD
    · exact P.nilpotent p hp.one_lt (branch_input _ _ bound) (e.deriv_nil nil) hD

theorem WeightedCI.negative (H : WeightedCI V) (field : FieldRange k A)
    (pos : 0 < s) (shift : Shift V s D.toLinearMap) : D = 0 :=
  theorem_two H field shift (.inl pos)

theorem WeightedCI.nilpotent (H : WeightedCI V) (field : FieldRange k A)
    (nil : IsNilpotent D.toLinearMap) (shift : Shift V 0 D.toLinearMap) : D = 0 :=
  theorem_two H field shift (.inr ⟨rfl,nil⟩)

/-- The no-unipotents assertion used for Corollary 3. -/
theorem GradedAction.no_unipotents [CharZero k] (act : GradedAction k G A)
    (H : WeightedCI act.grade) (g : G) (hg : IsNilpotent (act.rep g - 1)) :
    act.rep g = 1 :=
  no_unipotent act (fun _ nil shift => H.nilpotent (.inl inferInstance) nil shift) g hg

/-- Simultaneous equivariant splitting for the whole graded automorphism group.
In characteristic zero the proof transfers finite-field splittings. -/
theorem WeightedCI.splitting (H : WeightedCI V) (field : FieldRange k A)
    (pos : 0 < s) : Nonempty (Splitting V s) := by
  obtain ⟨ι,_,wt,I,F,P,square,⟨e⟩⟩ := H.minimize
  have := H.finite
  have := Module.Finite.equiv e.alg.toLinearEquiv
  apply Nonempty.map e.pull
  rcases field with hz | ⟨p,hp,_,_,bound⟩
  · exact P.rational_splitting square (rows_in_finite_fields _ _) pos
  · have : Fact p.Prime := ⟨hp⟩
    rw [e.alg.toLinearEquiv.finrank_eq] at bound
    exact finite_splitting p bound P square (branch_input _ _ bound) pos

theorem GradedAction.split_defect (act : GradedAction k G A) (H : WeightedCI act.grade)
    (field : FieldRange k A) (pos : 0 < s) : IsSplitMono (act.data s).defect := by
  obtain ⟨r⟩ := H.splitting field pos
  exact r.split act

variable {C : Type w} {E : Pages.Family.{u,w,b} k C}

theorem GradedAction.collapse (act : GradedAction k G A) (H : WeightedCI act.grade)
    (field : FieldRange k A) (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) :
    Pages.Collapse E :=
  Pages.collapse support pairs (fun _ pos _ => act.split_defect H field pos)

/-- Theorem 1 for spectral sequences equipped with the Serre coefficient data. -/
theorem theorem_one [CharZero k] (act : GradedAction k G A) (H : WeightedCI act.grade)
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E :=
  act.collapse H (.inl inferInstance) support pairs

/-- Theorem 5 for spectral sequences equipped with the Serre coefficient data. -/
theorem theorem_five [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (dim : finrank k A < p) (act : GradedAction k G A) (H : WeightedCI act.grade)
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E :=
  act.collapse H (.inr ⟨p,hp.out,inferInstance,inferInstance,dim⟩) support pairs

end Monodromy
