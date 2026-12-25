module

public import ArbitraryMonodromy.SingularBarExtension
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! Graded free modules, with explicit coordinates for gluing local sections. -/

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {A B C F : DGA ℚ} {n i j l : ℕ}

structure Frame (F : DGA ℚ) where
  dim : ℕ → ℕ
  b (j : ℕ) : Basis (Fin (dim j)) ℚ (F.obj j)

namespace Frame
variable (I : Frame F)

abbrev Pack (A : DGA ℚ) (n : ℕ) :=
  ∀ i j, PLift (i+j=n) → Fin (I.dim j) → A.obj i

def pr (A : DGA ℚ) (e : i+j=n) (a : Fin (I.dim j)) :
    I.Pack A n →ₗ[ℚ] A.obj i where
  toFun x := x i j ⟨e⟩ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def put (A : DGA ℚ) (e : i+j=n) : A.obj i →ₗ[ℚ] F.obj j →ₗ[ℚ] I.Pack A n :=
  LinearMap.mk₂ ℚ (fun x y p q h a => let _eq := h.down; if he : i=p then
    (I.b q).repr ((show j=q by omega) ▸ y) a • (show A.obj p from he ▸ x) else 0)
    (by intro x z y; funext p q h a; have hh := h.down; by_cases he : i=p <;> simp [he]; subst p; obtain rfl : q = j := (by omega); simp [smul_add])
    (by intro c x y; funext p q h a; have hh := h.down; by_cases he : i=p <;> simp [he]; subst p; obtain rfl : q = j := (by omega); exact smul_comm _ _ _)
    (by intro x y z; funext p q h a; have hh := h.down; by_cases he : i=p <;> simp [he]; subst p; obtain rfl : q = j := (by omega); simp [add_smul])
    (by intro c x y; funext p q h a; have hh := h.down; by_cases he : i=p <;> simp [he]; subst p; obtain rfl : q = j := (by omega); simp [smul_smul])

lemma put_same (e : i+j=n) (x : A.obj i) (y : F.obj j) (a : Fin (I.dim j)) :
    I.put A e x y i j ⟨e⟩ a = (I.b j).repr y a • x := dite_eq_left rfl

lemma put_other {p q : ℕ} (e : i+j=n) (h : p+q=n) (ne : i ≠ p) (x : A.obj i)
    (y : F.obj j) (a : Fin (I.dim q)) : I.put A e x y p q ⟨h⟩ a = 0 := dite_eq_right ne

def map (f : A.Hom B) (n : ℕ) : I.Pack A n →ₗ[ℚ] I.Pack B n where
  toFun x i j e a := f.map i (x i j e a)
  map_add' _ _ := funext fun _ => funext fun _ => funext fun _ => funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => funext fun _ => funext fun _ => funext fun _ => map_smul _ _ _

lemma map_put (f : A.Hom B) (e : i+j=n) (x : A.obj i) (y : F.obj j) :
    I.map f n (I.put A e x y) = I.put B e (f.map i x) y := by
  funext p q h a
  obtain ⟨h⟩ := h
  change f.map p _ = _
  by_cases he : i = p
  · subst p
    obtain rfl : q = j := by omega
    rw [put_same,put_same,map_smul]
  · rw [put_other _ e h he,put_other _ e h he,map_zero]

variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable (f : ∀ i j, i+j=n → A.obj i →ₗ[ℚ] F.obj j →ₗ[ℚ] V)

def fold : I.Pack A n →ₗ[ℚ] V :=
  ∑ j : Fin (n+1), ∑ a : Fin (I.dim j),
    ((f (n-j) j (by omega)).flip (I.b j a)).comp (I.pr A (by omega : n-j+j=n) a)

lemma fold_put (e : i+j=n) (x : A.obj i) (y : F.obj j) :
    I.fold f (I.put A e x y) = f i j e x y := by
  rw [fold,LinearMap.sum_apply,Finset.sum_eq_single (⟨j,by omega⟩ : Fin (n+1))]
  · rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply,LinearMap.flip_apply,pr,LinearMap.coe_mk,AddHom.coe_mk]
    have aux (p : ℕ) (h : p+j=n) :
        ∑ a, f p j h (I.put A e x y p j ⟨h⟩ a) (I.b j a) = f i j e x y := by
      have ep : p = i := by omega
      subst p
      simp only [put_same,LinearMap.map_smul₂]
      simpa only [map_sum,map_smul] using congrArg (f i j e x) ((I.b j).sum_repr y)
    exact aux _ _
  · intro t _ ht
    have ne : t.val ≠ j := fun h => ht (Fin.ext h)
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    change f _ _ _ (I.put A e x y (n-t) t ⟨by omega⟩ a) _ = 0
    rw [put_other _ e _ (by omega),LinearMap.map_zero₂]
  · simp

lemma pr_put (e : i+j=n) (x : A.obj i) (a b : Fin (I.dim j)) :
    I.pr A e a (I.put A e x (I.b j b)) = if b=a then x else 0 := by
  change I.put A e x (I.b j b) i j ⟨e⟩ a = _
  rw [put_same,Basis.repr_self,Finsupp.single_apply]
  split <;> split <;> simp_all [eq_comm]

lemma expand (z : I.Pack A n) :
    (∑ j : Fin (n+1), ∑ a : Fin (I.dim j), I.put A (by omega : n-j+j=n)
       (z (n-j) j ⟨by omega⟩ a) (I.b j a)) = z := by
  have hh : ∀ u v : I.Pack A n, (∀ i j (e : i+j=n) a, I.pr A e a u = v i j ⟨e⟩ a) → u=v := by
    intro u v eq; funext i j h a; exact eq i j h.down a
  apply hh
  intro i j e a
  rw [map_sum,Finset.sum_eq_single (⟨j,by omega⟩ : Fin (n+1))]
  · rw [map_sum]
    have aux (p : ℕ) (h : p+j=n) :
        ∑ b, I.pr A e a (I.put A h (z p j ⟨h⟩ b) (I.b j b)) = z i j ⟨e⟩ a := by
      have ep : p=i := by omega
      subst p
      simp only [pr_put,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact aux _ _
  · intro t _ ht
    have ne : t.val ≠ j := fun h => ht (Fin.ext h)
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro b _
    exact I.put_other (by omega : n-t.val+t.val=n) e (by omega : n-t.val ≠ i) (z _ _ ⟨by omega⟩ b) (I.b t b) a
  · simp

lemma ext {g h : I.Pack A n →ₗ[ℚ] V}
    (eq : ∀ i j e x y, g (I.put A (i:=i) (j:=j) e x y) = h (I.put A e x y)) :
    g = h := by
  apply LinearMap.ext
  intro z
  rw [← I.expand z]
  simp only [map_sum,eq]

end Frame
end Monodromy.PL.Bar
