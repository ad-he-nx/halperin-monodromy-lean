module

public import ArbitraryMonodromy.ClosedTotal
public import ArbitraryMonodromy.SingularGeneratorPartial

@[expose] public section

/-! Total algebra and graded differential of a commutative differential graded algebra. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
variable (A : DGA ℚ) {n i j l : ℕ}

abbrev F (n : ℕ) := (A.obj n : Type)
abbrev Total := ⨁ n, F A n
abbrev embed (n : ℕ) := DirectSum.lof ℚ ℕ (F A) n

def one : F A 0 := A.unit
def m (x : F A i) (y : F A j) := A.mul _ _ _ rfl x y
def g (i : ℕ) (x : F A i) : GradedMonoid (F A) := .mk i x

lemma adjust (e : i+j=n) (x : F A i) (y : F A j) :
    g A (i+j) (m A x y) = g A n (A.mul i j n e x y) := by
  subst n
  rfl

lemma assoc (x : F A i) (y : F A j) (z : F A l) :
    g A (i+j+l) (m A (m A x y) z) = g A (i+(j+l)) (m A x (m A y z)) := by
  rw [adjust A (Nat.add_assoc i j l).symm x (m A y z)]
  exact congrArg (g A _) ((A.assoc i j l x y z))

lemma left (x : F A n) :
    g A (0+n) (m A (one A) x) = g A n x := by
  rw [adjust A (Nat.zero_add n)]
  exact congrArg (g A _) ((A.one_mul n x))

lemma right (x : F A n) :
    g A (n+0) (m A x (one A)) = g A n x := by
  rw [adjust A (Nat.add_zero n)]
  exact congrArg (g A _) ((A.mul_one n x))

scoped instance : GradedMonoid.GOne (F A) where
  one := one A
scoped instance : GradedMonoid.GMul (F A) where
  mul := fun x y => m A x y
scoped instance : DirectSum.GRing (F A) where
  mul_zero := fun x => map_zero (A.mul _ _ _ rfl x)
  zero_mul := fun y => LinearMap.map_zero₂ (A.mul _ _ _ rfl) y
  mul_add := fun x y z => map_add (A.mul _ _ _ rfl x) y z
  add_mul := fun x y z => LinearMap.map_add₂ (A.mul _ _ _ rfl) x y z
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
  exact congrArg (g A _) (congrArg (r • ·) ((A.one_mul n x)))

lemma right_scalar (r : ℚ) (x : F A n) :
    g A (n+0) (m A x (r • one A)) = g A n (r • x) := by
  rw [adjust A (Nat.add_zero n),map_smul]
  exact congrArg (g A _) (congrArg (r • ·) ((A.mul_one n x)))

scoped instance : DirectSum.GAlgebra ℚ (F A) where
  toFun := ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (one A)).toAddMonoidHom
  map_one := one_smul ℚ (one A)
  map_mul r s := by
    change g A 0 ((r*s) • one A) = g A (0+0) (m A (r • one A) (s • one A))
    rw [left_scalar,mul_smul]
  commutes r x := (left_scalar A r x.snd).trans (right_scalar A r x.snd).symm
  smul_def r x := (left_scalar A r x.snd).symm

lemma embed_mul (e : i+j=n) (x : F A i) (y : F A j) :
    embed A i x * embed A j y = embed A n (A.mul _ _ _ e x y) := by
  subst n
  exact DirectSum.of_mul_of (A := F A) x y

lemma embed_inj (i : ℕ) : Function.Injective (embed A i) :=
  DirectSum.of_injective (β := F A) i

lemma central (hn : Even n) (x : F A n) : embed A n x ∈ Subalgebra.center ℚ (Total A) := by
  apply Subalgebra.mem_center_iff.mpr
  intro b
  induction b using DirectSum.induction_on with
  | zero => rw [zero_mul,mul_zero]
  | add b c hb hc => rw [add_mul,mul_add,hb,hc]
  | of i y =>
    change embed A i y * embed A n x = embed A n x * embed A i y
    rw [embed_mul A rfl,embed_mul A (Nat.add_comm n i),A.comm,(hn.mul_left i).neg_one_pow,one_smul]

def diff : Total A →ₗ[ℚ] Total A :=
  DirectSum.toModule ℚ ℕ (Total A) fun n => (embed A (n+1)).comp (A.d n)

lemma diff_embed (x : A.obj i) :
    diff A (embed A i x) = embed A (i+1) (A.d i x) :=
  by rw [diff,embed,DirectSum.toModule_lof]; rfl

lemma leibniz (x : A.obj i) (y : Total A) :
    diff A (embed A i x * y) =
      diff A (embed A i x) * y + (-1:ℚ)^i • (embed A i x * diff A y) := by
  induction y using DirectSum.induction_on with
  | zero => rw [mul_zero,map_zero,mul_zero,mul_zero,smul_zero,add_zero]
  | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,mul_add,mul_add,smul_add]; abel
  | of j y =>
    change diff A (embed A i x * embed A j y) = _
    rw [embed_mul A rfl,diff_embed,diff_embed]
    change _ = _ * embed A j y + _ • (embed A i x * diff A (embed A j y))
    rw [diff_embed,embed_mul A (show i+1+j=i+j+1 by omega),embed_mul A (show i+(j+1)=i+j+1 by omega),
      A.leibniz,map_add,map_smul]

lemma square (x : Total A) : diff A (diff A x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | of i x =>
    change diff A (diff A (embed A i x)) = _
    rw [diff_embed,diff_embed,A.dd,map_zero]

end Monodromy.PL.Raw

