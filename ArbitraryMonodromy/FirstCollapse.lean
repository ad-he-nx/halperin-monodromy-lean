module

public import ArbitraryMonodromy.FirstProduct
public import ArbitraryMonodromy.DescendNormalize
public import ArbitraryMonodromy.FilteredCollapse
public import ArbitraryMonodromy.DescendFilteredSingular

@[expose] public section

/-! The first-page criterion for singular cochains. Normalization,
convergence and the signed product on all subsequent pages are consequences. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    {F : Fibre k A} {N R : System k X}

theorem normalization (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :
    Normalization k X where
  representative := (data k X).normal_representative
  primitive := (data k X).normal_primitive

namespace FirstFormula
variable [PathConnectedSpace X] (I : FirstFormula π F) (b : X)
    (H : WeightedCI (F.grade ⟨b⟩)) (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (cup : I.Multiplicative (F.graded b H))
include even cup

theorem theorem_one [CharZero k] :
    Pages.Collapse (sequence k π).obj :=
  I.collapse (normalization k X) b H even (.inl inferInstance) cup

theorem theorem_five [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (small : Module.finrank k (A ⟨b⟩) < p) :
    Pages.Collapse (sequence k π).obj :=
  I.collapse (normalization k X) b H even (.inr ⟨p,hp.out,inferInstance,inferInstance,small⟩) cup

def graded (he : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥)
    (hc : I.Multiplicative (F.graded b H))
    (field : FieldRange k (A ⟨b⟩)) (M : System k X) (p q : ℤ) :
    ((cohomology k X).H p).obj (F.row M q) ≃ₗ[k] (abutment k π M (p+q)).Gr p :=
  Filtered.graded (L := (filtrationData k π).complexes) b H he field
    (I.second (normalization k X)) (pairing π k) (I.product (normalization k X) hc)
    M p q (bounded k π M) (abutment k π M (p+q))

end FirstFormula

end Monodromy.Singular
