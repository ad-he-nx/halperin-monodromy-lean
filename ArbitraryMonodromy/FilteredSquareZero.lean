module

public import ArbitraryMonodromy.SingularJet
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A graded square-zero extension of the underlying algebra, with
zero differential. This will give a test object for reading the two
coefficients of a free odd-generator extension. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l p q r : ℕ}

namespace SquareZero
variable (A : DGA k) (n : ℕ)

abbrev M (i : ℕ) := ∀ t : {t : ℕ // n+t=i}, A.obj t.val
abbrev Pair (i : ℕ) := A.obj i × M A n i

def act (i j l : ℕ) (e : i+j=l) : M A n i →ₗ[k] A.obj j →ₗ[k] M A n l :=
  if h : n ≤ i then
    LinearMap.mk₂ k (fun x y t =>
      A.mul (i-n) j t.val (by have := t.property; omega) (x ⟨i-n,by omega⟩) y)
      (fun x y z => funext fun _ => LinearMap.map_add₂ _ _ _ _)
      (fun c x y => funext fun _ => LinearMap.map_smul₂ _ _ _ _)
      (fun x y z => funext fun _ => map_add _ _ _)
      (fun c x y => funext fun _ => map_smul _ _ _)
  else 0

lemma act_apply (e : i+j=l) (u : n+p=i) (v : n+q=l)
    (x : M A n i) (y : A.obj j) :
    act A n i j l e x y ⟨q,v⟩ = A.mul p j q (by omega) (x ⟨p,u⟩) y := by
  obtain rfl : p = i-n := by omega
  rw [act,dite_eq_left (show n ≤ i by omega)]
  rfl

lemma act_one (x : M A n i) : act A n i 0 i rfl x A.unit = x := by
  funext t
  rcases t with ⟨t,ht⟩
  rw [act_apply A n _ ht ht,A.mul_one]

lemma act_assoc (e : i+j=p) (f : j+l=q) (g : p+l=r)
    (x : M A n i) (y : A.obj j) (z : A.obj l) :
    act A n p l r g (act A n i j p e x y) z =
      act A n i q r (by omega) x (A.mul j l q f y z) := by
  by_cases h : n ≤ i
  · funext t
    rcases t with ⟨t,ht⟩
    have hu : n+(i-n)=i := by omega
    have hv : n+((i-n)+j)=p := by omega
    rw [act_apply A n _ hv ht,act_apply A n _ hu hv,act_apply A n _ hu ht,
      A.assoc_to _ f]
  have zero {j l} (t : i+j=l) : act A n i j l t = 0 := by rw [act,dite_eq_right h]
  rw [zero e,zero (show i+q=r by omega),LinearMap.zero_apply,LinearMap.zero_apply,
    LinearMap.map_zero₂,LinearMap.zero_apply,LinearMap.zero_apply]

def mul (i j l : ℕ) (e : i+j=l) : Pair A n i →ₗ[k] Pair A n j →ₗ[k] Pair A n l :=
  LinearMap.mk₂ k (fun x y =>
    (A.mul i j l e x.1 y.1, act A n i j l e x.2 y.1 +
      (-1:k)^(i*j) • act A n j i l (by omega) y.2 x.1))
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_add,Prod.smul_mk]
      rw [smul_comm c])
    (fun x y z => by
      simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,smul_add,Prod.mk_add_mk]
      rw [add_add_add_comm])
    (fun c x y => by
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_add,Prod.smul_mk]
      rw [smul_comm c])

lemma fst (e : i+j=l) (x : Pair A n i) (y : Pair A n j) :
    (mul A n i j l e x y).1 = A.mul i j l e x.1 y.1 := rfl

lemma snd (e : i+j=l) (x : Pair A n i) (y : Pair A n j) :
    (mul A n i j l e x y).2 = act A n i j l e x.2 y.1 +
      (-1:k)^(i*j) • act A n j i l (by omega) y.2 x.1 := rfl

def unit : Pair A n 0 := (A.unit,0)

lemma one_mul (x : Pair A n i) : mul A n 0 i i (by omega) (unit A n) x = x := by
  apply Prod.ext
  · exact A.one_mul _ x.1
  rw [snd]
  simp only [unit,LinearMap.map_zero₂,zero_mul,pow_zero,one_smul,zero_add,act_one]

lemma mul_one (x : Pair A n i) : mul A n i 0 i rfl x (unit A n) = x := by
  apply Prod.ext
  · exact A.mul_one _ x.1
  rw [snd]
  simp only [unit,LinearMap.map_zero₂,smul_zero,add_zero,act_one]

lemma comm (x : Pair A n i) (y : Pair A n j) :
    mul A n i j (i+j) rfl x y = (-1:k)^(i*j) • mul A n j i (i+j) (by omega) y x := by
  apply Prod.ext
  · rw [Prod.smul_fst,fst,fst,A.comm]
  rw [Prod.smul_snd,snd,snd,smul_add,smul_smul,Nat.mul_comm j i,← pow_add,
    ← two_mul,pow_mul _ 2,neg_sq,one_pow,one_pow,one_smul]
  exact add_comm _ _

lemma assoc (x : Pair A n i) (y : Pair A n j) (z : Pair A n l) :
    mul A n (i+j) l (i+j+l) rfl (mul A n i j (i+j) rfl x y) z =
      mul A n i (j+l) (i+j+l) (by omega) x (mul A n j l (j+l) rfl y z) := by
  apply Prod.ext
  · simp only [fst,A.assoc]
  simp only [snd,fst]
  rw [LinearMap.map_add₂,LinearMap.map_smul₂,LinearMap.map_add₂,LinearMap.map_smul₂,
    smul_add,act_assoc A n _ (q:=j+l) rfl,
    act_assoc A n _ (q:=i+l) rfl,act_assoc A n _ (q:=i+l) (by omega) _ y.2,
    act_assoc A n _ (q:=i+j) (by omega) _ z.2,
    A.comm_to _ z.1 x.1,A.comm_to _ y.1 x.1,map_smul,map_smul,add_assoc _ (_ • _)]
  simp only [smul_smul,← pow_add]
  have h₁ : i*(j+l)+l*i = i*j+2*(i*l) := by ring
  have h₂ : i*(j+l)+(j*l+j*i) = (i+j)*l+2*(i*j) := by ring
  rw [h₁,h₂,pow_add _ (i*j),pow_add _ ((i+j)*l),pow_mul _ 2,pow_mul _ 2,
    neg_sq,one_pow,one_pow,one_pow,_root_.mul_one,_root_.mul_one]

def algebra : DGA k where
  obj i := ModuleCat.of k (Pair A n i)
  d _ := 0
  dd _ _ := rfl
  unit := unit A n
  closed := rfl
  mul := mul A n
  one_mul _ x := one_mul A n x
  mul_one _ x := mul_one A n x
  comm _ _ x y := comm A n x y
  assoc _ _ _ x y z := assoc A n x y z
  leibniz _ _ _ _ := by
    simp only [LinearMap.zero_apply,map_zero,smul_zero,zero_add]

end SquareZero
end Monodromy.PL.DGA
