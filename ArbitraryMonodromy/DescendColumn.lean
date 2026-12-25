module

public import ArbitraryMonodromy.DescendReadZero
public import ArbitraryMonodromy.DescendSections
public import ArbitraryMonodromy.FirstCollapse

@[expose] public section

/-! E₂ in column zero is the space of global sections of the tensor
row, with its pointwise description by restriction to the fibres. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


def column (L : System k X) (n : ℕ) :
    (complex k π L).E 2 (0,n) ≃ₗ[k] sections (C.F.row L n) :=
  (LinearEquiv.ofBijective _ ((C.formula.row L n).bijective (normalization k X) 0)).trans
    (sectionsEquiv (C.F.row L n)).symm

lemma column_point (L : System k X) (n : ℕ) (z : (complex k π L).E 2 (0,n)) (x : X) :
    (C.column L n z).val ⟨x⟩ =
      C.B.atPoint C.h L n x (Vertical.embed π (r := 2) (by decide) L n z x) := by
  obtain ⟨z,rfl⟩ := Filtered.repr z
  let R := C.formula.row L n
  change ((sectionsEquiv (C.F.row L n)).symm
    ((Singular.D k X).toH 0 _ (R.cycle 0 z))).val ⟨x⟩ = _
  rw [sectionsEquiv_point]
  exact C.read_zero_point L n ((complex k π L).forgetZ 1 (0,n) z) x

lemma column_restrict (L : System k X) (n : ℕ) (z : (complex k π L).E 2 (0,n)) (x : X) :
    C.B.rowEquiv C.h L n ⟨x⟩ ((C.column L n z).val ⟨x⟩) =
      Vertical.trivialH π L n x (Vertical.embed π (r := 2) (by decide) L n z x) := by
  rw [column_point,C.B.rowEquiv_atPoint]

end Calculation
end Monodromy.Singular.Lift
