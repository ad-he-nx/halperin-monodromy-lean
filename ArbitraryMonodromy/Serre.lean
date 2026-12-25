module

public import ArbitraryMonodromy.ColumnLeibniz

@[expose] public section

/-!
Theorems 1 and 5 for cohomological spectral sequences with the ordinary
Serre E₂ identification and multiplicative structure. The comparison
with the filtered cochains of a fibration is a separate topological input.
-/

noncomputable section
namespace Monodromy.Serre
open CategoryTheory Module TensorProduct Pages Coefficients
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    {M N R : Rep.{u} k G}

variable {C : Base.{u,v,w} k G} {I : Identification P E C}

/-- Collapse at every bidegree for every local coefficient representation,
simultaneously. The inputs mention neither derivations nor the universal
classes used to detect the differentials. -/
theorem collapse (I : Identification P E C) (cups : Pairings I)
    (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥)
    (field : FieldRange k A) : Pages.Collapse E := by
  obtain ⟨p⟩ := P.projectors H
  have support := (I.second p).even_rows H even
  exact Coefficients.collapse (I.second p) (fun _ _ h => cups.products p h support) H even field

theorem theorem_one [CharZero k] (I : Identification P E C) (cups : Pairings I)
    (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥) : Pages.Collapse E :=
  collapse I cups H even (.inl inferInstance)

theorem theorem_five [Finite k] (q : ℕ) [CharP k q] [hq : Fact q.Prime]
    (dim : finrank k A < q) (I : Identification P E C) (cups : Pairings I)
    (H : WeightedCI P.grade) (even : ∀ i, Odd i → P.grade i = ⊥) : Pages.Collapse E :=
  collapse I cups H even (.inr ⟨q,hq.out,inferInstance,inferInstance,dim⟩)

end Monodromy.Serre
