module

public import ArbitraryMonodromy.DescendReadFormula
public import ArbitraryMonodromy.DescendAgreement
public import ArbitraryMonodromy.FilteredShift

@[expose] public section

/-! The comparison data for a Serre fibration follow from relative
simplex lifting and a finite model of each fibre. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


theorem shift_of_faces (h : ∀ V : ModuleCat.{u} k, FaceIso π V) : Shift k π where
  onto := by
    intro p q c L z
    obtain ⟨x,hx,he⟩ := baseCup_surj (h _) rfl (q := q) (readZ_closed z)
    exact ⟨⟨x,hx⟩,he⟩
  ker := by
    intro p q s L x
    exact baseCup_inj (h (L.obj (stalk s))) rfl (q := q) (s := s)
      (x := x.val) x.property

end Monodromy.Singular.Lift

namespace Monodromy.Singular.Fib.Bundle
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {A : FundamentalGroupoid X → Type u}
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (B : Bundle π k A) [∀ x, FiniteDimensional k (A x)]

def calculation (h : SerreLifting π) : Lift.Calculation k π A where
  B := B
  h := h.condition k
  ha := h.agreement k
  sh := Lift.shift_of_faces (B.faceIso (h.agreement k))

end Monodromy.Singular.Fib.Bundle
