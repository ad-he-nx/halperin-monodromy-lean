module

public import ArbitraryMonodromy.SingularBarTensor

@[expose] public section

/-! Koszul multiplication on the underlying graded tensor product. -/

noncomputable section
namespace Monodromy.PL.Bar.Tensor

variable (A B : DGA ℚ) {i j l p q r n m : ℕ}

def mulLeft (e : i+j=n) (h : n+m=l) (a : A.obj i) (b : B.obj j) :
    Space A B m →ₗ[ℚ] Space A B l :=
  lift A B fun p q g =>
    ((-1:ℚ)^(j*p)) • LinearMap.mk₂ ℚ (fun x y =>
      pair A B (by omega : i+p+(j+q)=l)
        (A.mul i p (i+p) rfl a x) (B.mul j q (j+q) rfl b y))
      (fun _ _ _ => by rw [map_add,LinearMap.map_add₂])
      (fun _ _ _ => by rw [map_smul,LinearMap.map_smul₂])
      (fun _ _ _ => by rw [map_add,map_add])
      (fun _ _ _ => by rw [map_smul,map_smul])

lemma mulLeft_pair (e : i+j=n) (g : p+q=m) (h : n+m=l)
    (a : A.obj i) (b : B.obj j) (x : A.obj p) (y : B.obj q) :
    mulLeft A B e h a b (pair A B g x y) =
      (-1:ℚ)^(j*p) • pair A B (by omega : i+p+(j+q)=l)
        (A.mul i p (i+p) rfl a x) (B.mul j q (j+q) rfl b y) := by
  rw [mulLeft,lift_pair]
  rfl

def mul (h : n+m=l) : Space A B n →ₗ[ℚ] Space A B m →ₗ[ℚ] Space A B l :=
  lift A B fun i j e =>
    LinearMap.mk₂ ℚ (mulLeft A B e h)
      (fun _ _ _ => ext A B fun _ _ _ _ _ => by
        rw [LinearMap.add_apply,mulLeft_pair,mulLeft_pair,mulLeft_pair,
          LinearMap.map_add₂,LinearMap.map_add₂,smul_add])
      (fun c _ _ => ext A B fun _ _ _ _ _ => by
        rw [LinearMap.smul_apply,mulLeft_pair,mulLeft_pair,LinearMap.map_smul₂,
          LinearMap.map_smul₂,smul_comm c])
      (fun _ _ _ => ext A B fun _ _ _ _ _ => by
        rw [LinearMap.add_apply,mulLeft_pair,mulLeft_pair,mulLeft_pair,
          LinearMap.map_add₂,map_add,smul_add])
      (fun c _ _ => ext A B fun _ _ _ _ _ => by
        rw [LinearMap.smul_apply,mulLeft_pair,mulLeft_pair,LinearMap.map_smul₂,
          map_smul,smul_comm c])

lemma mul_pair (e : i+j=n) (g : p+q=m) (h : n+m=l)
    (a : A.obj i) (b : B.obj j) (x : A.obj p) (y : B.obj q) :
    mul A B h (pair A B e a b) (pair A B g x y) =
      (-1:ℚ)^(j*p) • pair A B (by omega : i+p+(j+q)=l)
        (A.mul i p (i+p) rfl a x) (B.mul j q (j+q) rfl b y) := by
  rw [mul,lift_pair]
  exact mulLeft_pair A B e g h a b x y

lemma mul_pair_to {r s : ℕ} (e : i+j=n) (g : p+q=m) (h : n+m=l)
    (u : i+p=r) (v : j+q=s) (a : A.obj i) (b : B.obj j) (x : A.obj p) (y : B.obj q) :
    mul A B h (pair A B e a b) (pair A B g x y) =
      (-1:ℚ)^(j*p) • pair A B (by omega : r+s=l)
        (A.mul i p r u a x) (B.mul j q s v b y) := by
  subst r s
  exact mul_pair A B e g h a b x y

end Monodromy.PL.Bar.Tensor
