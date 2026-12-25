module

public import ArbitraryMonodromy.PureDepth
public import ArbitraryMonodromy.SingularPurePolynomial
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-! Noetherianity of the polynomial module of all Koszul cycles. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

lemma scale_one (x : space F) : scale F 1 x = x := by
  induction F with
  | nil => exact one_mul (show S from x)
  | cons f F ih =>
    obtain ⟨a,b⟩ := x
    exact Prod.ext (ih a) (ih b)

lemma scale_scalar (a : k) (x : space F) : scale F (C a) x = a • x := by
  induction F with
  | nil => exact (Algebra.smul_def a (show S from x)).symm
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    exact Prod.ext (ih x) (ih y)

def act (x : space F) : S →ₗ[k] space F where
  toFun g := scale F g x
  map_add' g h := scale_add g h x
  map_smul' a g := by
    change scale F (a • g) x = a • scale F g x
    rw [Algebra.smul_def,scale_mul]
    exact scale_scalar _ _

scoped instance polynomial (F : Seq) : Module S (space F) where
  smul g x := scale F g x
  smul_zero g := map_zero (scale F g)
  smul_add g x y := map_add (scale F g) x y
  one_smul x := scale_one x
  mul_smul := scale_mul
  add_smul := scale_add
  zero_smul := scale_zero

theorem space_finite (F : Seq) : Module.Finite S (space F) := by
  induction F with
  | nil => exact inferInstanceAs (Module.Finite S S)
  | cons f F ih => exact inferInstanceAs (Module.Finite S (space F × space F))

def cycleModule (F : Seq) : Submodule S (space F) where
  carrier := {x | d F x = 0}
  add_mem' {x y} hx hy := (map_add (d F) x y).trans (by rw [show d F x = 0 from hx,show d F y = 0 from hy,add_zero])
  zero_mem' := map_zero _
  smul_mem' g x hx := by
    change d F (scale F g x) = 0
    rw [d_scale,show d F x = 0 from hx,map_zero]

theorem finite_generators [Fintype ι] (F : Seq) :
    ∃ T : Finset (space F), Submodule.span S (T : Set (space F)) = cycleModule F := by
  have := space_finite F
  exact IsNoetherian.noetherian _

end Monodromy.Pure
