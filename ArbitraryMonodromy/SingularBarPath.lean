module

public import ArbitraryMonodromy.SingularBarAssign
public import ArbitraryMonodromy.SingularBarExtend
public import ArbitraryMonodromy.SingularBarTensorMaps

@[expose] public section

/-! The algebraic path extension of a minimal model.

The total algebra is contractible in positive degrees. As a graded
algebra it is the coproduct of the base and the free algebra on the
desuspension of its indecomposables. The latter is the fibre, with
zero differential. This construction does not require finite type. -/

noncomputable section
namespace Monodromy.PL.Bar
open DGA.Minimal

variable (B : DGA ℚ) (hb : B.unit ≠ 0) {n m i j l : ℕ}

namespace Path

abbrev tensor := Tensor.algebra (limit B) (fibre B)

def out : (total B).GradedHom (tensor B) :=
  assign B hb (Tensor.left _ _) (Tensor.right _ _)

def into : (tensor B).GradedHom (total B) :=
  Tensor.universal (base B hb).graded (sectionMap B)

lemma out_base (x : (limit B).obj i) :
    (out B hb).map i ((base B hb).map i x) = (Tensor.left _ (fibre B)).map i x :=
  assign_base B hb _ _ x

lemma out_section (x : (fibre B).obj i) :
    (out B hb).map i ((sectionMap B).map i x) = (Tensor.right (limit B) _).map i x :=
  assign_section B hb _ _ x

lemma out_prod (e : i+j=n) (x : (limit B).obj i) (y : (fibre B).obj j) :
    (out B hb).map n ((total B).mul i j n e ((base B hb).map i x) ((sectionMap B).map j y)) =
      Tensor.pair (limit B) (fibre B) e x y := by
  rw [DGA.GradedHom.map_mul,out_base,out_section]
  exact Tensor.left_right _ _ _ _ _

lemma into_pair (e : i+j=n) (x : (limit B).obj i) (y : (fibre B).obj j) :
    (into B hb).map n (Tensor.pair (limit B) (fibre B) e x y) =
      (total B).mul i j n e ((base B hb).map i x) ((sectionMap B).map j y) :=
  Tensor.fold_pair (base B hb).graded (sectionMap B) e x y

lemma into_out (z : (total B).obj n) :
    (into B hb).map n ((out B hb).map n z) = z := by
  apply unique B hb ((into B hb).comp (out B hb)) (DGA.Hom.id _).graded _ _ n z
  · intro j x
    change (into B hb).map _ ((out B hb).map _ ((base B hb).map j x)) = _
    rw [out_base]
    exact Tensor.universal_left (base B hb).graded (sectionMap B) x
  · intro j y
    change (into B hb).map _ ((out B hb).map _ ((sectionMap B).map j y)) = _
    rw [out_section]
    exact Tensor.universal_right (base B hb).graded (sectionMap B) y

lemma out_into (z : (tensor B).obj n) :
    (out B hb).map n ((into B hb).map n z) = z := by
  change Tensor.Space (limit B) (fibre B) n at z
  induction z using Tensor.induction (limit B) (fibre B) with
  | zero => exact map_zero (((out B hb).map n).comp ((into B hb).map n))
  | atom i j e a b => rw [into_pair,out_prod]
  | add x y hx hy => erw [map_add,map_add,hx,hy]; rfl

def normalForm (n : ℕ) : (total B).obj n ≃ₗ[ℚ] Tensor.Space (limit B) (fibre B) n :=
  LinearEquiv.ofLinearMap ((out B hb).map n) ((into B hb).map n)
    (LinearMap.ext (out_into B hb)) (LinearMap.ext (into_out B hb))

lemma span (n : ℕ) (U : Submodule ℚ ((total B).obj n))
    (h : ∀ i j e x y, (total B).mul i j n e ((base B hb).map i x) ((sectionMap B).map j y) ∈ U)
    (z : (total B).obj n) : z ∈ U := by
  rw [← into_out B hb z]
  generalize (out B hb).map n z = w
  change Tensor.Space (limit B) (fibre B) n at w
  induction w using Tensor.induction (limit B) (fibre B) with
  | zero => erw [map_zero]; exact Submodule.zero_mem _
  | atom i j e a b => rw [into_pair]; exact h i j e a b
  | add x y hx hy => erw [map_add]; exact Submodule.add_mem _ hx hy

lemma linear (n : ℕ) {V : Type} [AddCommGroup V] [Module ℚ V]
    (f : ∀ i j, i+j=n → (limit B).obj i →ₗ[ℚ] (fibre B).obj j →ₗ[ℚ] V) :
    ∃ T : (total B).obj n →ₗ[ℚ] V, ∀ i j e x y,
      T ((total B).mul i j n e ((base B hb).map i x) ((sectionMap B).map j y)) = f i j e x y := by
  refine ⟨(Tensor.lift (limit B) (fibre B) f).comp ((out B hb).map n),?_⟩
  intro i j e x y
  erw [LinearMap.comp_apply,out_prod,Tensor.lift_pair]

def free : Free (desuspend (limit B)) (fibre B) where
  generator i := (Disk.generator (W B) i).comp (indecomposables B i).symm.toLinearMap
  span U hu hg hm := by
    refine (Disk.free (W B)).span U hu ?_ hm
    intro i v
    have hv := hg i (indecomposables B i v)
    rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] at hv
    exact hv
  lift T g := by
    obtain ⟨p,hp⟩ := (Disk.free (W B)).lift T
      (fun i => (g i).comp (indecomposables B i).toLinearMap)
    refine ⟨p,fun i v => ?_⟩
    change p.map _ ((Disk.free (W B)).generator i ((indecomposables B i).symm v)) = _
    rw [hp,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]

end Path

/-- An algebraic based-path extension of the minimal model.
The target DGA is only required to have nonzero unit. -/
def extension : Extension (limit B) where
  P := Path.total B
  F := Path.fibre B
  ι := Path.base B hb
  ρ := Disk.descend (Path.W B)
  lift := Path.sectionMap B
  zero_d _ _ := rfl
  section_eq _ := Disk.descend_section _
  constants := (Path.free B).constants
  unit_ne := Disk.fibre_unit_ne _ B hb
  kills _ := Path.base_kills B hb
  exact i x h := ⟨Disk.h _ i x,Disk.exact _ x h⟩
  degreeZero := Disk.constants _
  extends_to := Path.extends_to B hb
  span := Path.span B hb
  linear n := Path.linear B hb n
  free := Path.free B

end Monodromy.PL.Bar
