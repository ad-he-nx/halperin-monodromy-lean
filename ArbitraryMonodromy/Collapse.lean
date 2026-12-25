module

public import ArbitraryMonodromy.LocalProducts

@[expose] public section

/-!
Topological reduction on a path-connected base. All the cohomology and
pairing data in the theorem statements are now indexed by local systems
on X. Monodromy, universal classes, splittings and the comparison between
representations and local systems are internal to the proof.
-/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) {x y z : FundamentalGroupoid X}

variable [PathConnectedSpace X] {C : Cohomology.{u,v,w} k X} {E : Sequence.{u,v,w} k X}

namespace Formula

/-- For a system of fibre algebras with even graded complete-intersection
stalk at b, the E₂ formula and standard cup product axioms imply that
every differential on every local system vanishes from E₂ on. -/
theorem collapse (H : WeightedCI (F.grade ⟨b⟩)) (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (field : FieldRange k (A ⟨b⟩)) (I : Formula F E C) (cups : Products I (F.graded b H)) :
    Pages.Collapse E.obj :=
  LocalSystems.collapse b E F (I.based b) (cups.based b) H even field

theorem theorem_one [CharZero k] (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) (I : Formula F E C)
    (cups : Products I (F.graded b H)) : Pages.Collapse E.obj :=
  collapse b F H even (.inl inferInstance) I cups

theorem theorem_five [Finite k] (q : ℕ) [CharP k q] [hq : Fact q.Prime]
    (dim : Module.finrank k (A ⟨b⟩) < q) (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) (I : Formula F E C)
    (cups : Products I (F.graded b H)) : Pages.Collapse E.obj :=
  collapse b F H even (.inr ⟨q,hq.out,inferInstance,inferInstance,dim⟩) I cups

end Formula
end Monodromy.LocalSystems
