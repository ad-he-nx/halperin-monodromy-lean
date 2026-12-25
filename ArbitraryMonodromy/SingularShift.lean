module

public import ArbitraryMonodromy.SingularGradedFree

@[expose] public section

/-! The shifted graded module and its square-zero algebra. A graded map
into this algebra with first component the identity encodes a graded
derivation of degree minus t. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (A : DGA k) (t : ℕ) {i j l p q r : ℕ}

namespace Shift

abbrev M (i : ℕ) := ∀ n : ℕ, PLift (t+n=i) → A.obj n

def right (i j l : ℕ) (e : i+j=l) : M A t i →ₗ[k] A.obj j →ₗ[k] M A t l :=
  LinearMap.mk₂ k (fun x y n h =>
    if hi : t ≤ i then A.mul (i-t) j n (by have := h.down; omega) (x _ ⟨by omega⟩) y else 0)
    (fun x y z => funext fun n => funext fun h => by
      by_cases hi : t ≤ i
      · simp only [hi,dite_true,Pi.add_apply,LinearMap.map_add₂]
      simp only [hi,dite_false,Pi.add_apply,add_zero])
    (fun c x y => funext fun n => funext fun h => by
      by_cases hi : t ≤ i
      · simp only [hi,dite_true,Pi.smul_apply,LinearMap.map_smul₂]
      simp only [hi,dite_false,Pi.smul_apply,smul_zero])
    (fun x y z => funext fun n => funext fun h => by
      by_cases hi : t ≤ i
      · simp only [hi,dite_true,Pi.add_apply,map_add]
      simp only [hi,dite_false,Pi.add_apply,add_zero])
    (fun c x y => funext fun n => funext fun h => by
      by_cases hi : t ≤ i
      · simp only [hi,dite_true,Pi.smul_apply,map_smul]
      simp only [hi,dite_false,Pi.smul_apply,smul_zero])

lemma right_apply (e : i+j=l) (x : M A t i) (y : A.obj j)
    (hp : t+p=i) (hq : t+q=l) :
    right A t i j l e x y q ⟨hq⟩ = A.mul p j q (by omega) (x p ⟨hp⟩) y := by
  obtain rfl : p = i-t := by omega
  exact dite_eq_left (show t ≤ i by omega)

lemma small (hi : i < t) (x : M A t i) : x = 0 := by
  funext n h
  have := h.down
  omega

lemma right_assoc (e : i+j=p) (f : j+l=q) (g : p+l=r)
    (x : M A t i) (y : A.obj j) (z : A.obj l) :
    right A t p l r g (right A t i j p e x y) z =
      right A t i q r (by omega) x (A.mul j l q f y z) := by
  by_cases hi : t ≤ i
  · funext n hn
    obtain ⟨hn⟩ := hn
    rw [right_apply A t _ _ _ (p := p-t) (by omega),
      right_apply A t _ _ _ (p := i-t) (by omega),
      right_apply A t _ _ _ (p := i-t) (by omega)]
    exact A.assoc_to _ f _ _ _ _
  rw [small A t (by omega) x,LinearMap.map_zero₂,LinearMap.map_zero₂,LinearMap.map_zero₂]

lemma right_unit (x : M A t i) : right A t i 0 i rfl x A.unit = x := by
  funext n hn
  obtain ⟨hn⟩ := hn
  rw [right_apply A t _ _ _ hn,A.mul_one]

abbrev Pair (i : ℕ) := A.obj i × M A t i

def mul (i j l : ℕ) (e : i+j=l) : Pair A t i →ₗ[k] Pair A t j →ₗ[k] Pair A t l :=
  LinearMap.mk₂ k (fun x y =>
    (A.mul i j l e x.1 y.1, right A t i j l e x.2 y.1 +
      (-1:k)^(i*j) • right A t j i l (by omega) y.2 x.1))
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.smul_apply,map_smul,smul_add,Prod.smul_mk]
      rw [smul_comm c])
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_add,Prod.smul_mk]
      rw [smul_comm c])

lemma fst (e : i+j=l) (x : Pair A t i) (y : Pair A t j) :
    (mul A t i j l e x y).1 = A.mul i j l e x.1 y.1 := rfl

lemma snd (e : i+j=l) (x : Pair A t i) (y : Pair A t j) :
    (mul A t i j l e x y).2 = right A t i j l e x.2 y.1 +
      (-1:k)^(i*j) • right A t j i l (by omega) y.2 x.1 := rfl

lemma comm (x : Pair A t i) (y : Pair A t j) :
    mul A t i j (i+j) rfl x y = (-1:k)^(i*j) • mul A t j i (i+j) (by omega) y x := by
  apply Prod.ext
  · rw [Prod.smul_fst,fst,fst,A.comm]
  rw [Prod.smul_snd,snd,snd,smul_add,smul_smul,Nat.mul_comm j i,← pow_add,
    ← two_mul,pow_mul _ 2,neg_sq,one_pow,one_pow,one_smul,add_comm (_ • _)]

lemma assoc (x : Pair A t i) (y : Pair A t j) (z : Pair A t l) :
    mul A t (i+j) l (i+j+l) rfl (mul A t i j (i+j) rfl x y) z =
      mul A t i (j+l) (i+j+l) (by omega) x (mul A t j l (j+l) rfl y z) := by
  apply Prod.ext
  · simp only [fst,A.assoc]
  simp only [snd,fst]
  rw [LinearMap.map_add₂,LinearMap.map_smul₂,LinearMap.map_add₂,LinearMap.map_smul₂,smul_add]
  rw [right_assoc A t _ (q := j+l) rfl _ x.2 y.1 z.1,
    right_assoc A t _ (q := i+l) rfl _ y.2 x.1 z.1,
    right_assoc A t _ (q := i+l) (by omega) _ y.2 z.1 x.1,
    right_assoc A t _ (q := i+j) (by omega) _ z.2 y.1 x.1,
    A.comm_to _ z.1 x.1,A.comm_to _ y.1 x.1,map_smul,map_smul,
    add_assoc _ (_ • _)]
  rw [Nat.add_mul,Nat.mul_add,pow_add,pow_add,smul_smul,smul_smul,smul_smul]
  simp only [Nat.mul_comm l i,Nat.mul_comm j i]
  have e (u : ℕ) : (-1:k)^u * (-1:k)^u = 1 := by
    rw [← pow_add,← two_mul,pow_mul _ 2,neg_sq,one_pow,one_pow]
  rw [mul_assoc (_ ^ _) (_ ^ _) (_ ^ _),e,_root_.mul_one]
  rw [mul_comm _ ((-1:k)^(i*j)),← mul_assoc,← mul_assoc,e,_root_.one_mul]

def unit : Pair A t 0 := (A.unit,0)

lemma one_mul (x : Pair A t i) : mul A t 0 i i (by omega) (unit A t) x = x := by
  apply Prod.ext
  · exact A.one_mul _ x.1
  rw [snd]
  simp only [unit,LinearMap.map_zero₂,Nat.zero_mul,pow_zero,one_smul,zero_add,right_unit]

lemma mul_one (x : Pair A t i) : mul A t i 0 i rfl x (unit A t) = x := by
  apply Prod.ext
  · exact A.mul_one _ x.1
  rw [snd]
  simp only [unit,right_unit,LinearMap.map_zero₂,smul_zero,add_zero]

def algebra : DGA k where
  obj i := ModuleCat.of k (Pair A t i)
  d _ := 0
  dd _ _ := rfl
  unit := unit A t
  closed := rfl
  mul := mul A t
  one_mul _ x := one_mul A t x
  mul_one _ x := mul_one A t x
  comm _ _ x y := comm A t x y
  assoc _ _ _ x y z := assoc A t x y z
  leibniz _ _ _ _ := by
    rw [LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.zero_apply,LinearMap.map_zero₂,
      map_zero,smul_zero,add_zero]

def project : (algebra A t).GradedHom A where
  map _ := LinearMap.fst k _ _
  map_unit := rfl
  map_mul _ _ _ _ _ _ := rfl

def pick (x : A.obj i) : M A t (t+i) := fun j e =>
  (show i=j by have := e.down; omega) ▸ x

lemma pick_self (x : A.obj i) : pick A t x i ⟨rfl⟩ = x := rfl

end Shift
end Monodromy.PL.DGA
