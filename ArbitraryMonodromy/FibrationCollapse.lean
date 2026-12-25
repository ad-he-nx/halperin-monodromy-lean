module

public import ArbitraryMonodromy.FirstCollapse
public import ArbitraryMonodromy.LiftProduct
public import ArbitraryMonodromy.DescendCalculation
public import ArbitraryMonodromy.SingularBased

@[expose] public section

/-! The Serre collapse theorems for the filtered singular cochains of a fibration.
The only algebraic input concerns the cohomology of one actual fibre. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {π : C(Y,X)}
    {A : Type u} [CommRing A] [Algebra k A]

namespace Fib.SerreLifting
variable (h : SerreLifting π) (b : X) (M : Model k (fibre π b) A)

/-- Use paths to the basepoint to express all stalks in a single algebra.
Transport is conjugated by those paths and can have arbitrary image. -/
def system : Fibre k (fun _ : FundamentalGroupoid X => A) :=
  (M.extend π (h.condition k) b).toFibre (h.condition k)

theorem system_grade (x : FundamentalGroupoid X) :
    (h.system b M).grade x = M.grade :=
  M.extend_grade π (h.condition k) b x

def calculation [FiniteDimensional k A] :
    Lift.Calculation k π (fun _ => A) :=
  (M.extend π (h.condition k) b).calculation h

def firstPage [FiniteDimensional k A] : FirstFormula π (h.system b M) :=
  (h.calculation b M).formula

theorem first_product [FiniteDimensional k A] (gr : (h.system b M).Graded) :
    (h.firstPage b M).Multiplicative gr :=
  (h.calculation b M).product_law gr

def secondPage [FiniteDimensional k A] : Comparison π (h.system b M) :=
  (h.firstPage b M).second (normalization k X)

theorem second_product [FiniteDimensional k A] (gr : (h.system b M).Graded) :
    ProductComparison π (h.system b M) (h.secondPage b M) gr :=
  (h.firstPage b M).product (normalization k X) (h.first_product b M gr)

include h in
theorem degenerates (H : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥)
    (field : FieldRange k A) : Pages.Collapse (sequence k π).obj := by
  let _ : FiniteDimensional k A := H.finite
  have W : WeightedCI ((h.system b M).grade ⟨b⟩) := by rw [system_grade]; exact H
  have he : ∀ i, Odd i → (h.system b M).grade ⟨b⟩ i = ⊥ := by rw [system_grade]; exact even
  exact (h.firstPage b M).collapse (normalization k X) b W he field (h.first_product b M _)

def graded (H : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥)
    (field : FieldRange k A) (L : System k X) (p q : ℤ) :
    ((cohomology k X).H p).obj ((h.system b M).row L q) ≃ₗ[k]
      (abutment k π L (p+q)).Gr p := by
  let _ : FiniteDimensional k A := H.finite
  have W : WeightedCI ((h.system b M).grade ⟨b⟩) := by rw [system_grade]; exact H
  have he : ∀ i, Odd i → (h.system b M).grade ⟨b⟩ i = ⊥ := by rw [system_grade]; exact even
  exact (h.firstPage b M).graded b W he (h.first_product b M _) field L p q

include h in
theorem theorem_one [CharZero k] (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) : Pages.Collapse (sequence k π).obj :=
  h.degenerates b M H even (.inl inferInstance)

include h in
theorem theorem_five [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (small : Module.finrank k A < p) (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) : Pages.Collapse (sequence k π).obj :=
  h.degenerates b M H even (.inr ⟨p,hp.out,inferInstance,inferInstance,small⟩)

end Fib.SerreLifting

end Monodromy.Singular
