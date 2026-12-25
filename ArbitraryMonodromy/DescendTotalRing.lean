module

public import ArbitraryMonodromy.DescendScalarCup

@[expose] public section

/-! The canonical cohomology algebra of a topological space.
Homogeneous multiplication is the singular cup product. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y] {i j l n : ℕ}


def homogeneous (i : ℕ) (x : H k Y i) : GradedMonoid (H k Y) := .mk i x

lemma homogeneous_mul (e : i+j=n) (x : H k Y i) (y : H k Y j) :
    homogeneous (i+j) (cupH x y) = homogeneous n (scalarProduct e x y) := by
  subst n
  rfl

lemma homogeneous_assoc (x : H k Y i) (y : H k Y j) (z : H k Y l) :
    homogeneous (i+j+l) (cupH (cupH x y) z) = homogeneous (i+(j+l)) (cupH x (cupH y z)) := by
  rw [homogeneous_mul (Nat.add_assoc i j l) (cupH x y) z,
    scalarProduct_assoc _ rfl]
  rfl

lemma homogeneous_left (x : H k Y n) :
    homogeneous (0+n) (cupH (oneH k Y) x) = homogeneous n x := by
  rw [homogeneous_mul (Nat.zero_add n),scalarProduct_left]

lemma homogeneous_right (x : H k Y n) :
    homogeneous (n+0) (cupH x (oneH k Y)) = homogeneous n x := by
  rw [homogeneous_mul (Nat.add_zero n),scalarProduct_right]

scoped instance gradedOne : GradedMonoid.GOne (H k Y) where
  one := oneH k Y

scoped instance gradedMul : GradedMonoid.GMul (H k Y) where
  mul := fun x y => cupH x y

scoped instance gradedRing : DirectSum.GRing (H k Y) where
  mul_zero := fun x => map_zero (cupH x)
  zero_mul := fun y => LinearMap.map_zero₂ cupH y
  mul_add := fun x y z => map_add (cupH x) y z
  add_mul := fun x y z => LinearMap.map_add₂ cupH x y z
  one_mul := fun a => homogeneous_left a.snd
  mul_one := fun a => homogeneous_right a.snd
  mul_assoc := fun a b c => homogeneous_assoc a.snd b.snd c.snd
  natCast n := n • oneH k Y
  natCast_zero := zero_smul ℕ (oneH k Y)
  natCast_succ n := succ_nsmul (oneH k Y) n
  intCast n := n • oneH k Y
  intCast_ofNat n := natCast_zsmul (oneH k Y) n
  intCast_negSucc_ofNat n := negSucc_zsmul (oneH k Y) n

lemma homogeneous_smul_left (r : k) (x : H k Y n) :
    homogeneous (0+n) (cupH (r • oneH k Y) x) = homogeneous n (r • x) := by
  rw [homogeneous_mul (Nat.zero_add n),map_smul,LinearMap.smul_apply,scalarProduct_left]

lemma homogeneous_smul_right (r : k) (x : H k Y n) :
    homogeneous (n+0) (cupH x (r • oneH k Y)) = homogeneous n (r • x) := by
  rw [homogeneous_mul (Nat.add_zero n),map_smul,scalarProduct_right]

scoped instance gradedAlgebra : DirectSum.GAlgebra k (H k Y) where
  toFun := ((LinearMap.id : k →ₗ[k] k).smulRight (oneH k Y)).toAddMonoidHom
  map_one := one_smul k (oneH k Y)
  map_mul r s := by
    change homogeneous 0 ((r*s) • oneH k Y) =
      homogeneous (0+0) (cupH (r • oneH k Y) (s • oneH k Y))
    rw [homogeneous_smul_left,mul_smul]
  commutes r x := (homogeneous_smul_left r x.snd).trans (homogeneous_smul_right r x.snd).symm
  smul_def r x := (homogeneous_smul_left r x.snd).symm

lemma single_mul (x : H k Y i) (y : H k Y j) :
    single i x * single j y = single (i+j) (cupH x y) :=
  DirectSum.of_mul_of (A := H k Y) x y

lemma one_def : (1 : Total k Y) = single 0 (oneH k Y) := rfl

example : Ring (Total k Y) := inferInstance
example : Algebra k (Total k Y) := inferInstance

end Monodromy.Singular.Fib
