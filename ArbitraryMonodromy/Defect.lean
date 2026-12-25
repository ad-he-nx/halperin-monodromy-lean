module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The three coefficient maps in §1. We can include the target of the defect
in the full bilinear space, since the maps to be split are still equivariant. -/

noncomputable section
open CategoryTheory

namespace Monodromy
universe u v w

/-- The three ways of applying T at a multiplication vertex. The object E
collects the endomorphisms of a fixed shift and B holds bilinear outputs. -/
structure LeibnizData (k : Type u) (G : Type v) [Field k] [Group G] where
  E : Rep.{w} k G
  B : Rep.{w} k G
  post : E ⟶ B
  left : E ⟶ B
  right : E ⟶ B

variable {k : Type u} {G : Type v} [Field k] [Group G]
    {A : Type w} [CommRing A] [Algebra k A]

def LeibnizData.defect (L : LeibnizData k G) := L.post - L.left - L.right

def LeibnizData.mkLinear {X Y : Type w} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (ρ : Representation k G X) (σ : Representation k G Y)
    (a b c : X →ₗ[k] Y) (ha : ∀ g x, a (ρ g x) = σ g (a x))
    (hb : ∀ g x, b (ρ g x) = σ g (b x)) (hc : ∀ g x, c (ρ g x) = σ g (c x)) :
    LeibnizData.{u,v,w} k G where
  E := Rep.of ρ
  B := Rep.of σ
  post := Rep.ofHom (a.intertwiningMap_of_isIntertwiningMap ρ σ ha)
  left := Rep.ofHom (b.intertwiningMap_of_isIntertwiningMap ρ σ hb)
  right := Rep.ofHom (c.intertwiningMap_of_isIntertwiningMap ρ σ hc)

/-- A representation acting by multiplicative maps preserving given subspaces.
No semisimplicity is assumed. -/
structure GradedAction (k : Type u) (G : Type v) (A : Type w) [Field k] [Group G]
    [CommRing A] [Algebra k A] where
  rep : Representation k G A
  grade : ℤ → Submodule k A
  mul : ∀ g x y, rep g (x * y) = rep g x * rep g y
  stable : ∀ g d x, x ∈ grade d → rep g x ∈ grade d

namespace GradedAction
variable (P : GradedAction k G A) (s : ℤ)

/-- Endomorphisms of shift −s. -/
def shifts : Submodule k (A →ₗ[k] A) where
  carrier := { T | ∀ d, ∀ x ∈ P.grade d, T x ∈ P.grade (d - s) }
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' ha hb d x hx := Submodule.add_mem _ (ha d x hx) (hb d x hx)
  smul_mem' c _ ha d x hx := Submodule.smul_mem _ c (ha d x hx)

def ends : Representation k G (P.shifts s) :=
  (P.rep.linHom P.rep).subrepresentation _ fun g _ hT d x hx =>
    P.stable g _ _ (hT d _ (P.stable g⁻¹ d x hx))

def binary : Representation k G (A →ₗ[k] A →ₗ[k] A) :=
  P.rep.linHom (P.rep.linHom P.rep)

def after : P.shifts s →ₗ[k] A →ₗ[k] A →ₗ[k] A where
  toFun T := (LinearMap.mul k A).compr₂ T.val
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def first : P.shifts s →ₗ[k] A →ₗ[k] A →ₗ[k] A where
  toFun T := (LinearMap.mul k A).comp T.val
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact smul_mul_assoc _ _ _

def second : P.shifts s →ₗ[k] A →ₗ[k] A →ₗ[k] A where
  toFun T := (LinearMap.mul k A).compl₂ T.val
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' r T := by
    ext x y
    change x * (r • T.val y) = r • (x * T.val y)
    exact mul_smul_comm _ _ _

lemma after_equivariant (g : G) (T : P.shifts s) :
    P.after s (P.ends s g T) = P.binary g (P.after s T) := by
  ext x y
  change P.rep g (T.val (P.rep g⁻¹ (x * y))) =
    P.rep g (T.val (P.rep g⁻¹ x * P.rep g⁻¹ y))
  rw [P.mul]

lemma first_equivariant (g : G) (T : P.shifts s) :
    P.first s (P.ends s g T) = P.binary g (P.first s T) := by
  ext x y
  change P.rep g (T.val (P.rep g⁻¹ x)) * y =
    P.rep g (T.val (P.rep g⁻¹ x) * P.rep g⁻¹ y)
  rw [P.mul, Representation.self_inv_apply]

lemma second_equivariant (g : G) (T : P.shifts s) :
    P.second s (P.ends s g T) = P.binary g (P.second s T) := by
  ext x y
  change x * P.rep g (T.val (P.rep g⁻¹ y)) =
    P.rep g (P.rep g⁻¹ x * T.val (P.rep g⁻¹ y))
  rw [P.mul, Representation.self_inv_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Bundle the three maps as morphisms of representations. -/
def data : LeibnizData.{u,v,w} k G :=
  LeibnizData.mkLinear (X := P.shifts s) (Y := A →ₗ[k] A →ₗ[k] A)
    (P.ends s) P.binary (P.after s) (P.first s) (P.second s)
    (P.after_equivariant s) (P.first_equivariant s) (P.second_equivariant s)

def atPair (x y : A) (B : A →ₗ[k] A →ₗ[k] A) : A := B x y

lemma defect_apply (T : P.shifts s) (x y : A) :
    atPair (k := k) x y ((P.data s).defect.hom T) =
      T.val (x * y) - T.val x * y - x * T.val y := rfl

/-- The kernel really is the space of shifted derivations. -/
theorem defect_injective (vanish : ∀ D : Derivation k A A,
    D.toLinearMap ∈ P.shifts s → D = 0) : Function.Injective (P.data s).defect.hom := by
  apply (injective_iff_map_eq_zero _).2
  intro T hT
  change P.shifts s at T
  have rule : ∀ x y, T.val (x * y) = x • T.val y + y • T.val x := by
    intro x y
    have he := P.defect_apply s T x y
    rw [hT] at he
    change 0 = _ at he
    rw [smul_eq_mul, smul_eq_mul, mul_comm y, add_comm]
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he.symm)
  have hz := vanish (Derivation.mk' T.val rule) T.property
  exact Subtype.ext (congrArg Derivation.toLinearMap hz)

end GradedAction

end Monodromy
