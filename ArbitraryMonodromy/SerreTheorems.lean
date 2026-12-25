module

public import ArbitraryMonodromy.FibrationCollapse
public import ArbitraryMonodromy.SingularDiskSerre

@[expose] public section

/-! Main fibration results using the ordinary homotopy lifting property for finite cubes. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] {π : C(Y,X)}
    {A : Type u} [CommRing A] [Algebra k A]

namespace Fib.DiskLifting
variable (h : DiskLifting π) (b : X) (M : Model k (fibre π b) A)

abbrev system := h.serre.system b M

/-- Natural in the coefficient system on the base, for any graded
model of finite total dimension. -/
def secondPage [FiniteDimensional k A] : Comparison π (h.system b M) :=
  h.serre.secondPage b M

theorem second_product [FiniteDimensional k A] (gr : (h.system b M).Graded) :
    ProductComparison π (h.system b M) (h.secondPage b M) gr :=
  h.serre.second_product b M gr

include h in
/-- Theorem 1, in fact for every field of characteristic zero. -/
theorem theorem_one [CharZero k] (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) : Pages.Collapse (sequence k π).obj :=
  h.serre.theorem_one b M H even

include h in
/-- Theorem 5 for finite fields with characteristic strictly larger
than the total dimension of the fibre cohomology. -/
theorem theorem_five [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    (small : Module.finrank k A < p) (H : WeightedCI M.grade)
    (even : ∀ i, Odd i → M.grade i = ⊥) : Pages.Collapse (sequence k π).obj :=
  h.serre.theorem_five b M p small H even

/-- Cohomology of the base with the tensor row identifies with the
associated graded piece of singular cohomology on the total space. -/
def graded (H : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥)
    (field : FieldRange k A) (L : System k X) (p q : ℤ) :
    ((cohomology k X).H p).obj ((h.system b M).row L q) ≃ₗ[k]
      (abutment k π L (p+q)).Gr p :=
  h.serre.graded b M H even field L p q

end Fib.DiskLifting

end Monodromy.Singular
