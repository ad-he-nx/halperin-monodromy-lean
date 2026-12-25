module

public import ArbitraryMonodromy.SerreSequence
public import ArbitraryMonodromy.DescendFilteredProduct
public import ArbitraryMonodromy.FilteredSerre

@[expose] public section

/-! The collapse proof for the actual filtered singular cochains of a
continuous map with arbitrary pulled-back coefficients. The fibration argument later
identifies E₂, including its product. Neither a
spectral sequence nor a choice of cohomology operations is an input. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (π : ContinuousMap Y X)

def pairing (k : Type u) [Field k] :
    Filtered.Pairing (filtrationData k π).complexes :=
  fun c => (filtrationData k π).pair c (multiplicative k π) (leibniz k π)

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) [PathConnectedSpace X] (b : X)

abbrev Comparison := Formula F (sequence k π) (cohomology k X)

def ProductComparison (I : Comparison π F) (gr : F.Graded) :=
  Filtered.Second (H := (filtrationData k π).complexes) I gr (pairing π k)

theorem collapse (H : WeightedCI (F.grade ⟨b⟩)) (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (field : FieldRange k (A ⟨b⟩)) (I : Comparison π F) (cup : ProductComparison π F I (F.graded b H)) :
    Pages.Collapse (sequence k π).obj :=
  Filtered.collapse (H := (filtrationData k π).complexes) b H even field I (pairing π k) cup

theorem theorem_one [CharZero k] (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (I : Comparison π F) (cup : ProductComparison π F I (F.graded b H)) :
    Pages.Collapse (sequence k π).obj :=
  collapse π F b H even (.inl inferInstance) I cup

theorem theorem_five [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (small : Module.finrank k (A ⟨b⟩) < p) (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (I : Comparison π F) (cup : ProductComparison π F I (F.graded b H)) :
    Pages.Collapse (sequence k π).obj :=
  collapse π F b H even (.inr ⟨p,hp.out,inferInstance,inferInstance,small⟩) I cup

end Monodromy.Singular
