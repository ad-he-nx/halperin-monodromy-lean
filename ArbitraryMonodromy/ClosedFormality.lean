module

public import ArbitraryMonodromy.ClosedModel
public import ArbitraryMonodromy.ClosedQuotient

@[expose] public section

/-! Even weighted complete intersections imply formality over the rational numbers. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

open Singular Singular.Fib
variable {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R] [Algebra ℚ R]
    (M : Model ℚ Y R)

/-- Rational formality, in the zigzag formulation. The cohomology of
the algebra at the right endpoint is tautologically the algebra itself. -/
def Formal (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ (B D : DGA ℚ) (b : B.Hom (rationalForms Y)) (q : B.Hom D),
    b.QuasiIso ∧ q.QuasiIso ∧ ∀ n, D.d n = 0

theorem HasPureModel.formal (h : HasPureModel Y) : Formal Y := by
  obtain ⟨ι,_,w,hw,L,B,g,b,_,_,_,T,hg,hb⟩ := h
  obtain ⟨q,hq,_⟩ := T.quasi hg (reduced _ hw)
  exact ⟨B,quotient _ hw,b,q,hb,hq,fun _ => rfl⟩

theorem formality (H : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) :
    Formal Y := (pure_model M H even).formal

end Monodromy.PL.Closed

