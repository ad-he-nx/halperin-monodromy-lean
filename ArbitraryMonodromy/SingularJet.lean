module

public import ArbitraryMonodromy.SingularGenerators

@[expose] public section

/-! The algebra of pairs of a value and a formal differential.
It supplies a test assignment detecting the original coefficients,
even if the prescribed differential is not exact in that algebra. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (A : DGA k) {n i j l p q r : ℕ}

lemma comm_to (e : i+j=l) (x : A.obj i) (y : A.obj j) :
    A.mul i j l e x y = (-1:k)^(i*j) • A.mul j i l (by omega) y x := by
  subst l
  exact A.comm _ _ x y

lemma assoc_to (e : i+j=p) (f : j+l=q) (g : p+l=r)
    (x : A.obj i) (y : A.obj j) (z : A.obj l) :
    A.mul p l r g (A.mul i j p e x y) z =
      A.mul i q r (by omega) x (A.mul j l q f y z) := by
  subst p q r
  exact A.assoc _ _ _ x y z

namespace Jet

abbrev Pair (i : ℕ) := A.obj i × A.obj (i+1)

def mul (i j l : ℕ) (e : i+j=l) : Pair A i →ₗ[k] Pair A j →ₗ[k] Pair A l :=
  LinearMap.mk₂ k (fun x y =>
    (A.mul i j l e x.1 y.1, A.mul (i+1) j (l+1) (by omega) x.2 y.1 +
      (-1:k)^i • A.mul i (j+1) (l+1) (by omega) x.1 y.2))
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,LinearMap.map_add₂,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.map_smul₂,smul_add,Prod.smul_mk]
      rw [smul_comm c])
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_add,Prod.smul_mk]
      rw [smul_comm c])

lemma fst (e : i+j=l) (x : Pair A i) (y : Pair A j) :
    (mul A i j l e x y).1 = A.mul i j l e x.1 y.1 := rfl

lemma snd (e : i+j=l) (x : Pair A i) (y : Pair A j) :
    (mul A i j l e x y).2 = A.mul (i+1) j (l+1) (by omega) x.2 y.1 +
      (-1:k)^i • A.mul i (j+1) (l+1) (by omega) x.1 y.2 := rfl

lemma comm (x : Pair A i) (y : Pair A j) :
    mul A i j (i+j) rfl x y = (-1:k)^(i*j) • mul A j i (i+j) (by omega) y x := by
  apply Prod.ext
  · rw [Prod.smul_fst,fst,fst,A.comm]
  rw [Prod.smul_snd,snd,snd,A.comm_to _ x.2 y.1,A.comm_to _ x.1 y.2,
    Nat.succ_mul,Nat.mul_succ,pow_add,pow_add,smul_add,add_comm (_ • _)]
  congr 1
  · simp only [smul_smul]
    rw [mul_left_comm,← pow_add,← two_mul,pow_mul _ 2 i,neg_sq,one_pow,one_pow,_root_.mul_one]
  · rw [smul_smul]

lemma assoc (x : Pair A i) (y : Pair A j) (z : Pair A l) :
    mul A (i+j) l (i+j+l) rfl (mul A i j (i+j) rfl x y) z =
      mul A i (j+l) (i+j+l) (by omega) x (mul A j l (j+l) rfl y z) := by
  apply Prod.ext
  · simp only [fst,A.assoc]
  simp only [snd,fst]
  rw [LinearMap.map_add₂,LinearMap.map_smul₂,map_add,map_smul,smul_add]
  rw [A.assoc_to _ (q := j+l) rfl _ x.2 y.1 z.1,
    A.assoc_to _ (q := j+l+1) (by omega) _ x.1 y.2 z.1,
    A.assoc_to _ (q := j+l+1) (by omega) _ x.1 y.1 z.2,pow_add,smul_smul,add_assoc _ (_ • _)]

def d (i : ℕ) : Pair A i →ₗ[k] Pair A (i+1) :=
  (LinearMap.snd k _ _).prod 0

def unit : Pair A 0 := (A.unit,0)

lemma one_mul (x : Pair A i) : mul A 0 i i (by omega) (unit A) x = x := by
  apply Prod.ext
  · exact A.one_mul _ x.1
  rw [snd]
  simp only [unit,LinearMap.map_zero₂,pow_zero,one_smul,zero_add,A.one_mul]

lemma mul_one (x : Pair A i) : mul A i 0 i rfl x (unit A) = x := by
  apply Prod.ext
  · exact A.mul_one _ x.1
  rw [snd]
  simp only [unit,A.mul_one,map_zero,smul_zero,add_zero]

lemma leibniz (x : Pair A i) (y : Pair A j) :
    d A (i+j) (mul A i j (i+j) rfl x y) =
      mul A (i+1) j (i+j+1) (by omega) (d A i x) y +
        (-1:k)^i • mul A i (j+1) (i+j+1) (by omega) x (d A j y) := by
  apply Prod.ext
  · rfl
  rw [Prod.snd_add,Prod.smul_snd,snd,snd]
  change (0 : A.obj (i+j+2)) =
    A.mul (i+2) j _ _ 0 y.1 + (-1:k)^(i+1) • A.mul (i+1) (j+1) _ _ x.2 y.2 +
      (-1:k)^i • (A.mul (i+1) (j+1) _ _ x.2 y.2 + (-1:k)^i • A.mul i (j+2) _ _ x.1 0)
  rw [LinearMap.map_zero₂,map_zero,smul_zero,zero_add,add_zero,
    pow_succ,mul_neg_one,neg_smul,neg_add_cancel]

end Jet

def jet : DGA k where
  obj i := ModuleCat.of k (Jet.Pair A i)
  d := Jet.d A
  dd _ _ := rfl
  unit := Jet.unit A
  closed := rfl
  mul := Jet.mul A
  one_mul _ x := Jet.one_mul A x
  mul_one _ x := Jet.mul_one A x
  comm _ _ x y := Jet.comm A x y
  assoc _ _ _ x y z := Jet.assoc A x y z
  leibniz _ _ x y := Jet.leibniz A x y

def intoJet : A.Hom A.jet where
  map i := LinearMap.prod LinearMap.id (A.d i)
  map_d i a := Prod.ext rfl (A.dd i a)
  map_unit := Prod.ext rfl A.closed
  map_mul i j l e x y := by
    subst l
    exact Prod.ext rfl (A.leibniz i j x y)

namespace Generators
variable {A} (G : Generators A n)

def jetTest : G.Test where
  T := A.jet
  base := A.intoJet
  image := LinearMap.prod 0 G.δ
  differential v := Prod.ext rfl (G.closed v).symm

theorem incl_injective (i : ℕ) : Function.Injective (G.incl.map i) := by
  intro a b h
  have he := congrArg (G.jetTest.lift.map i) h
  rw [Test.lift_incl,Test.lift_incl] at he
  exact congrArg (Prod.fst : Jet.Pair A i → A.obj i) he

end Generators
end Monodromy.PL.DGA
