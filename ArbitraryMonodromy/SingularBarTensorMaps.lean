module

public import ArbitraryMonodromy.SingularBarTensorAlgebra
public import ArbitraryMonodromy.SingularGraded

@[expose] public section

/-! The two coproduct inclusions and their graded universal property. -/

noncomputable section
namespace Monodromy.PL.Bar.Tensor

variable (A B : DGA ℚ) {i j l p q r n m : ℕ}

def left : A.GradedHom (algebra A B) where
  map n := (pair A B (Nat.add_zero n)).flip B.unit
  map_unit := rfl
  map_mul i p n e a x := by
    change pair A B (Nat.add_zero n) (A.mul _ _ _ e a x) B.unit =
      mul A B e (pair A B (Nat.add_zero i) a B.unit) (pair A B (Nat.add_zero p) x B.unit)
    rw [mul_pair_to A B _ _ _ e rfl,B.mul_one,zero_mul,pow_zero,one_smul]

def right : B.GradedHom (algebra A B) where
  map n := pair A B (Nat.zero_add n) A.unit
  map_unit := rfl
  map_mul i p n e a x := by
    change pair A B (Nat.zero_add n) A.unit (B.mul _ _ _ e a x) =
      mul A B e (pair A B (Nat.zero_add i) A.unit a) (pair A B (Nat.zero_add p) A.unit x)
    rw [mul_pair_to A B _ _ _ rfl e,A.one_mul,mul_zero,pow_zero,one_smul]

lemma left_right (e : i+j=n) (a : A.obj i) (b : B.obj j) :
    (algebra A B).mul i j n e ((left A B).map i a) ((right A B).map j b) =
      pair A B e a b := by
  change mul A B e (pair A B (Nat.add_zero i) a B.unit)
    (pair A B (Nat.zero_add j) A.unit b) = _
  rw [mul_pair_to A B _ _ _ (Nat.add_zero i) (Nat.zero_add j),
    A.mul_one,B.one_mul,mul_zero,pow_zero,one_smul]

lemma shuffle (e : i+j=n) (g : p+q=m) (h : n+m=l)
    (a : A.obj i) (b : A.obj j) (c : A.obj p) (d : A.obj q) :
    A.mul n m l h (A.mul i j n e a b) (A.mul p q m g c d) =
      (-1:ℚ)^(j*p) • A.mul (i+p) (j+q) l (by omega)
        (A.mul i p (i+p) rfl a c) (A.mul j q (j+q) rfl b d) := by
  rw [A.assoc_to e (rfl : j+m=j+m),
    ← A.assoc_to (rfl : j+p=j+p) g (by omega : j+p+q=j+m) b c d,
    A.comm_to _ b c,LinearMap.map_smul₂,map_smul,
    A.assoc_to _ (rfl : j+q=j+q) _ c b d,
    A.assoc_to (rfl : i+p=i+p) (by omega : p+(j+q)=j+m) _ a c]

variable {A B} {T : DGA ℚ} (f : A.GradedHom T) (g : B.GradedHom T)

def fold (n : ℕ) : Space A B n →ₗ[ℚ] T.obj n :=
  lift A B fun i j e =>
    LinearMap.mk₂ ℚ (fun x y => T.mul i j n e (f.map i x) (g.map j y))
      (fun _ _ _ => by rw [map_add,LinearMap.map_add₂])
      (fun _ _ _ => by rw [map_smul,LinearMap.map_smul₂])
      (fun _ _ _ => by rw [map_add,map_add])
      (fun _ _ _ => by rw [map_smul,map_smul])

lemma fold_pair (e : i+j=n) (a : A.obj i) (b : B.obj j) :
    fold f g n (pair A B e a b) = T.mul i j n e (f.map i a) (g.map j b) := by
  rw [fold,lift_pair];rfl

lemma fold_mul (h : n+m=l) (x : Space A B n) (y : Space A B m) :
    fold f g l (mul A B h x y) = T.mul n m l h (fold f g n x) (fold f g m y) := by
  induction x using induction A B with
  | zero => rw [LinearMap.map_zero₂,map_zero,map_zero,LinearMap.map_zero₂]
  | add x z hx hz => rw [LinearMap.map_add₂,map_add,map_add,LinearMap.map_add₂,hx,hz]
  | atom i j e a b =>
    induction y using induction A B with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add x z hx hz => rw [map_add,map_add,map_add,map_add,hx,hz]
    | atom p q u c d =>
      rw [mul_pair,map_smul,fold_pair,fold_pair,fold_pair,f.map_mul,g.map_mul,
        shuffle T e u h]

def universal : (algebra A B).GradedHom T where
  map := fold f g
  map_unit := by
    change fold f g 0 (pair A B rfl A.unit B.unit) = _
    rw [fold_pair,f.map_unit,g.map_unit,T.mul_one]
  map_mul _ _ _ := fold_mul f g

lemma universal_left (a : A.obj i) :
    (universal f g).map i ((left A B).map i a) = f.map i a := by
  change fold f g i (pair A B (Nat.add_zero i) a B.unit) = _
  rw [fold_pair,g.map_unit,T.mul_one]

lemma universal_right (b : B.obj j) :
    (universal f g).map j ((right A B).map j b) = g.map j b := by
  change fold f g j (pair A B (Nat.zero_add j) A.unit b) = _
  rw [fold_pair,f.map_unit,T.one_mul]

end Monodromy.PL.Bar.Tensor
