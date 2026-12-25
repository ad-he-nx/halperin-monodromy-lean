module

public import ArbitraryMonodromy.LiftExtract
public import ArbitraryMonodromy.CellValues
public import ArbitraryMonodromy.DescendLiftNatural

@[expose] public section

/-! The first page read as normalized cochains on the base in each nonnegative row. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    {N R : System k X}

namespace Lift

structure Calculation (k : Type u) [Field k] (π : C(Y,X)) (A : FundamentalGroupoid X → Type u)
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] where
  B : Fib.Bundle π k A
  h : Fib.Condition k π
  ha : Agreement k π
  sh : Shift k π

namespace Calculation
variable (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)] {p q : ℕ}

abbrev F (C : Calculation k π A) := C.B.toFibre C.h

def read (L : System k X) (p q : ℕ) :
    (complex k π L).E 1 (p,q) →ₗ[k] Cochains (C.F.row L q) p :=
  LinearMap.pi fun s => (C.B.liftEquiv C.h C.ha L s q).toLinearMap.comp (C.sh.extract L s q)

lemma read_apply (z : (complex k π L).E 1 (p,q)) (s : Simplex X p) :
    C.read L p q z s = C.B.liftEquiv C.h C.ha L s q (C.sh.extract L s q z) := rfl

lemma read_cell (z : (complex k π L).E 1 (p,q)) (c : Cell X p) :
    C.read L p q z c.val = C.B.liftEquiv C.h C.ha L c.val q
      (C.sh.equiv c L q (block π L p q c z)) := by
  rw [read_apply,Shift.extract_cell]

lemma read_normal (z : (complex k π L).E 1 (p,q)) : Normalized (C.read L p q z) := by
  apply (normalized_iff _).mpr
  intro s hs
  rw [read_apply,C.sh.extract_deg hs,map_zero]

theorem read_injective (L : System k X) (p q : ℕ) : Function.Injective (C.read L p q) := by
  intro x y he
  apply (firstEquiv π L p q).injective
  funext c
  have H := congrFun he c.val
  rw [read_cell,read_cell] at H
  exact (C.sh.equiv c L q).injective ((C.B.liftEquiv C.h C.ha L c.val q).injective H)

theorem read_image (x : Cochains (C.F.row L q) p) :
    (∃ z, C.read L p q z = x) ↔ Normalized x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact C.read_normal z
  · intro hx
    obtain ⟨z,hz⟩ := block_surjective π L p q (fun c =>
      (C.sh.equiv c L q).symm ((C.B.liftEquiv C.h C.ha L c.val q).symm (x c.val)))
    refine ⟨z,normalized_ext (C.read_normal z) hx fun c => ?_⟩
    rw [read_cell,hz,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Calculation
end Lift

end Monodromy.Singular
