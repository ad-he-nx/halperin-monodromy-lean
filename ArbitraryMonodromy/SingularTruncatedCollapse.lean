module

public import ArbitraryMonodromy.SingularTruncatedCount
public import ArbitraryMonodromy.FilteredDiskEdge

@[expose] public section

/-! Collapse and invariant cycles for a fibre whose cohomology is
truncated polynomial on one even class. In the two-dimensional case
only the dimensions of the positive degree groups need be given. -/

noncomputable section
namespace Monodromy.Singular.Fib
open Truncated CategoryTheory
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {d p : ℕ}

namespace Truncated.PowersOf
variable {a : H k Y d} (P : PowersOf a p) (even : Even d)

theorem weighted : WeightedCI (P.model Sphere.Idx).grade := by
  rw [P.model_grade]
  exact Powers.weighted (positive _ P.degree) (fun _ => Nat.zero_lt_of_lt P.size)

include even in
theorem even_rows : ∀ i, Odd i → (P.model Sphere.Idx).grade i = ⊥ := by
  rw [P.model_grade]
  exact fun _ h => Powers.even_piece _ (fun _ => even.natCast) h

end Truncated.PowersOf

namespace DiskLifting
variable [PathConnectedSpace X] {π : C(Y,X)} (h : DiskLifting π) (b : X)

include h

theorem truncated [CharZero k] {a : H k (fibre π b) d}
    (P : PowersOf a p) (even : Even d) :
    Pages.Collapse (sequence k π).obj :=
  h.theorem_one b (P.model Sphere.Idx) P.weighted (P.even_rows even)

theorem truncated_prime [Finite k] (q : ℕ) [CharP k q] [Fact q.Prime]
    {a : H k (fibre π b) d} (P : PowersOf a p) (even : Even d) (size : p < q) :
    Pages.Collapse (sequence k π).obj :=
  h.theorem_five b (P.model Sphere.Idx) q (by rw [Truncated.dim]; exact size)
    P.weighted (P.even_rows even)

theorem truncated_edge [CharZero k] {a : H k (fibre π b) d}
    (P : PowersOf a p) (even : Even d) (n : ℕ) (x : H k (fibre π b) n) :
    x ∈ LinearMap.range (mapH k (Vertical.inc π b) n) ↔
      ∀ g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b,
        (h.serre.condition k).move g n x = x :=
  h.scalar_invariant_cycles b (P.model Sphere.Idx) P.weighted (P.even_rows even)
    (.inl inferInstance) n x

variable [PathConnectedSpace (fibre π b)]

theorem even_sphere [CharZero k] (e : H k (fibre π b) (d+1) ≃ₗ[k] k)
    (even : Even (d+1))
    (vanish : ∀ i : ℕ, i+1 ≠ d+1 → Subsingleton (H k (fibre π b) (i+1))) :
    Pages.Collapse (sequence k π).obj :=
  h.truncated b (Sphere.powers e vanish) even

end DiskLifting
end Monodromy.Singular.Fib
