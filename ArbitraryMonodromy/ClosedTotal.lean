module

public import ArbitraryMonodromy.DescendDGACup
public import ArbitraryMonodromy.DescendTotalRing

@[expose] public section

/-! The direct sum ring of closed forms in a commutative differential graded algebra. -/

noncomputable section
namespace Monodromy.PL.Closed
open scoped DirectSum
variable (A : DGA ℚ) {n i j l : ℕ}

abbrev F (n : ℕ) := (A.Z n : Type)
abbrev Total := ⨁ n, F A n
abbrev embed (n : ℕ) := DirectSum.lof ℚ ℕ (F A) n

def one : F A 0 := ⟨A.unit,A.closed⟩
def m (x : F A i) (y : F A j) := A.cycles _ _ _ rfl x y
def g (i : ℕ) (x : F A i) : GradedMonoid (F A) := .mk i x

lemma adjust (e : i+j=n) (x : F A i) (y : F A j) :
    g A (i+j) (m A x y) = g A n (A.cycles i j n e x y) := by
  subst n
  rfl

lemma assoc (x : F A i) (y : F A j) (z : F A l) :
    g A (i+j+l) (m A (m A x y) z) = g A (i+(j+l)) (m A x (m A y z)) := by
  rw [adjust A (Nat.add_assoc i j l).symm x (m A y z)]
  exact congrArg (g A _) (Subtype.ext (A.assoc i j l x.val y.val z.val))

lemma left (x : F A n) :
    g A (0+n) (m A (one A) x) = g A n x := by
  rw [adjust A (Nat.zero_add n)]
  exact congrArg (g A _) (Subtype.ext (A.one_mul n x.val))

lemma right (x : F A n) :
    g A (n+0) (m A x (one A)) = g A n x := by
  rw [adjust A (Nat.add_zero n)]
  exact congrArg (g A _) (Subtype.ext (A.mul_one n x.val))

scoped instance : GradedMonoid.GOne (F A) where
  one := one A
scoped instance : GradedMonoid.GMul (F A) where
  mul := fun x y => m A x y
scoped instance : DirectSum.GRing (F A) where
  mul_zero := fun x => map_zero (A.cycles _ _ _ rfl x)
  zero_mul := fun y => LinearMap.map_zero₂ (A.cycles _ _ _ rfl) y
  mul_add := fun x y z => map_add (A.cycles _ _ _ rfl x) y z
  add_mul := fun x y z => LinearMap.map_add₂ (A.cycles _ _ _ rfl) x y z
  one_mul := fun a => left A a.snd
  mul_one := fun a => right A a.snd
  mul_assoc := fun a b c => assoc A a.snd b.snd c.snd
  natCast n := n • one A
  natCast_zero := zero_smul ℕ (one A)
  natCast_succ n := succ_nsmul (one A) n
  intCast n := n • one A
  intCast_ofNat n := natCast_zsmul (one A) n
  intCast_negSucc_ofNat n := negSucc_zsmul (one A) n

lemma left_scalar (r : ℚ) (x : F A n) :
    g A (0+n) (m A (r • one A) x) = g A n (r • x) := by
  rw [adjust A (Nat.zero_add n),LinearMap.map_smul₂]
  exact congrArg (g A _) (congrArg (r • ·) (Subtype.ext (A.one_mul n x.val)))

lemma right_scalar (r : ℚ) (x : F A n) :
    g A (n+0) (m A x (r • one A)) = g A n (r • x) := by
  rw [adjust A (Nat.add_zero n),map_smul]
  exact congrArg (g A _) (congrArg (r • ·) (Subtype.ext (A.mul_one n x.val)))

scoped instance : DirectSum.GAlgebra ℚ (F A) where
  toFun := ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (one A)).toAddMonoidHom
  map_one := one_smul ℚ (one A)
  map_mul r s := by
    change g A 0 ((r*s) • one A) = g A (0+0) (m A (r • one A) (s • one A))
    rw [left_scalar,mul_smul]
  commutes r x := (left_scalar A r x.snd).trans (right_scalar A r x.snd).symm
  smul_def r x := (left_scalar A r x.snd).symm

lemma embed_mul (e : i+j=n) (x : F A i) (y : F A j) :
    embed A i x * embed A j y = embed A n (A.cycles _ _ _ e x y) := by
  subst n
  exact DirectSum.of_mul_of (A := F A) x y

lemma embed_inj (i : ℕ) : Function.Injective (embed A i) :=
  DirectSum.of_injective (β := F A) i

end Monodromy.PL.Closed

