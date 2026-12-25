module

public import ArbitraryMonodromy.FilteredDeckShape
public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! A form on a simplicial set assigns a cochain to each simplex compatibly
with all face inclusions. The differential and product are pointwise. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Shape}

section
variable (A : Diagram k) (X : Shape)

def deckForms (n : ℕ) : Submodule k (∀ p : ℕ, X.obj p → A.obj p n) where
  carrier := {x | ∀ {p q} (f : Face q p) (s : X.obj p),
    A.res f n (x p s) = x q (X.face s f.toOrderHom)}
  add_mem' := by
    intro x y hx hy p q f s
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,map_add,hx f,hy f]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := by
    intro a x hx p q f s
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,map_smul,hx f]

def deckD (n : ℕ) : A.deckForms X n →ₗ[k] A.deckForms X (n+1) where
  toFun x := ⟨fun p s => A.d p n (x.val p s),by
    unfold deckForms
    intro p q f s
    rw [A.res_d,x.property f]⟩
  map_add' x y := Subtype.ext (funext fun p => funext fun s => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun p => funext fun s => map_smul _ _ _)

lemma deckD_apply (x : A.deckForms X n) (p : ℕ) (s : X.obj p) :
    (A.deckD X n x).val p s = A.d p n (x.val p s) := rfl

def deckSections (n : ℕ) : ModuleCat.{0} k := ModuleCat.of k ↥(A.deckForms X n)

abbrev deckRaw {n : ℕ} (x : A.deckSections X n) : A.deckForms X n := x

def deckSecD (n : ℕ) : A.deckSections X n →ₗ[k] A.deckSections X (n+1) := A.deckD X n

def deckZ (n : ℕ) := LinearMap.ker (A.deckSecD X n)

def deckIncoming (n : ℕ) : A.deckSections X n →ₗ[k] A.deckZ X (n+1) :=
  (A.deckSecD X n).codRestrict _ (fun x =>
    Subtype.ext (funext fun p => funext fun s => A.dd p n (x.val p s)))

def deckBoundaries : ∀ n : ℕ, Submodule k (A.deckZ X n)
  | 0 => ⊥
  | n+1 => LinearMap.range (A.deckIncoming X n)

abbrev deckH (n : ℕ) := A.deckZ X n ⧸ A.deckBoundaries X n

def deckToH (n : ℕ) : A.deckZ X n →ₗ[k] A.deckH X n := (A.deckBoundaries X n).mkQ

theorem deckOnto (n : ℕ) : Function.Surjective (A.deckToH X n) :=
  (A.deckBoundaries X n).mkQ_surjective

theorem deckKernel (n : ℕ) : LinearMap.ker (A.deckToH X n) = A.deckBoundaries X n :=
  (A.deckBoundaries X n).ker_mkQ

theorem deckZero_iff (z : A.deckZ X (n+1)) :
    A.deckToH X (n+1) z = 0 ↔ ∃ w, A.deckD X n w = z.val := by
  rw [← LinearMap.mem_ker, A.deckKernel, deckBoundaries,LinearMap.mem_range]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma deckClosed_at (z : A.deckZ X n) (p : ℕ) (s : X.obj p) : A.d p n (z.val.val p s) = 0 :=
  congrFun (congrFun (congrArg Subtype.val (show A.deckD X n z.val = 0 from z.property)) p) s

end

namespace Product
variable (P : Product A) (X : Shape)

def deckTimes (i j n : ℕ) (e : i+j=n) : A.deckForms X i →ₗ[k] A.deckForms X j →ₗ[k] A.deckForms X n :=
  LinearMap.mk₂ k (fun x y => ⟨fun p s => P.mul p i j n e (x.val p s) (y.val p s),by
    unfold deckForms
    intro p q f s
    rw [P.natural,x.property f,y.property f]⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => map_smul _ _ _))

lemma deckLeibniz_forms (x : A.deckForms X i) (y : A.deckForms X j) :
    A.deckD X (i+j) (P.deckTimes X i j (i+j) rfl x y) =
      P.deckTimes X (i+1) j (i+j+1) (by omega) (A.deckD X i x) y +
      (-1:k)^i • P.deckTimes X i (j+1) (i+j+1) (by omega) x (A.deckD X j y) :=
  Subtype.ext (funext fun p => funext fun s => P.leibniz _ _ _ (x.val p s) (y.val p s))

def deckSecTimes (i j n : ℕ) (e : i+j=n) : A.deckSections X i →ₗ[k] A.deckSections X j →ₗ[k] A.deckSections X n :=
  P.deckTimes X i j n e

def deckCycles (i j n : ℕ) (e : i+j=n) : A.deckZ X i →ₗ[k] A.deckZ X j →ₗ[k] A.deckZ X n :=
  LinearMap.mk₂ k (fun x y => ⟨P.deckSecTimes X i j n e x.val y.val,by
    subst n
    change A.deckD X _ (P.deckTimes X i j _ rfl (A.deckRaw X x.val) (A.deckRaw X y.val)) = 0
    rw [P.deckLeibniz_forms X,show A.deckD X i (A.deckRaw X x.val) = 0 from x.property,
      show A.deckD X j (A.deckRaw X y.val) = 0 from y.property,LinearMap.map_zero₂,map_zero,smul_zero,add_zero]⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ (P.deckSecTimes X i j n e) _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ (P.deckSecTimes X i j n e) _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

lemma deckExact_left (e : i+j=n) (x : A.deckZ X i) (hx : x ∈ A.deckBoundaries X i) (y : A.deckZ X j) :
    A.deckToH X n (P.deckCycles X i j n e x y) = 0 := by
  cases i with
  | zero =>
    rw [show x = 0 from hx,LinearMap.map_zero₂,map_zero]
  | succ i =>
    obtain ⟨a,rfl⟩ := LinearMap.mem_range.mp hx
    obtain rfl : n = i+j+1 := by omega
    apply (A.deckZero_iff X _).mpr
    refine ⟨P.deckTimes X i j (i+j) rfl (A.deckRaw X a) (A.deckRaw X y.val),?_⟩
    rw [P.deckLeibniz_forms X,show A.deckD X j (A.deckRaw X y.val) = 0 from y.property,map_zero,smul_zero,add_zero]
    rfl

lemma deckExact_right (e : i+j=n) (y : A.deckZ X j) (hy : y ∈ A.deckBoundaries X j) (x : A.deckZ X i) :
    A.deckToH X n (P.deckCycles X i j n e x y) = 0 := by
  cases j with
  | zero => rw [show y = 0 from hy,map_zero,map_zero]
  | succ j =>
    obtain ⟨b,rfl⟩ := LinearMap.mem_range.mp hy
    obtain rfl : n = i+j+1 := by omega
    apply (A.deckZero_iff X _).mpr
    refine ⟨((-1:k)^i)⁻¹ • P.deckTimes X i j (i+j) rfl (A.deckRaw X x.val) (A.deckRaw X b),?_⟩
    rw [map_smul,P.deckLeibniz_forms X,show A.deckD X i (A.deckRaw X x.val) = 0 from x.property,
      LinearMap.map_zero₂,zero_add,inv_smul_smul₀ (pow_ne_zero i (neg_ne_zero.mpr one_ne_zero))]
    rfl

def deckCup (i j : ℕ) : A.deckH X i →ₗ[k] A.deckH X j →ₗ[k] A.deckH X (i+j) :=
  CochainData.bilinearQuotient (A.deckBoundaries X i) (A.deckBoundaries X j) ((P.deckCycles X i j _ rfl).compr₂ (A.deckToH X _))
    (P.deckExact_left X rfl) (P.deckExact_right X rfl)

lemma deckCup_toH (x : A.deckZ X i) (y : A.deckZ X j) :
    P.deckCup X i j (A.deckToH X i x) (A.deckToH X j y) =
      A.deckToH X (i+j) (P.deckCycles X i j _ rfl x y) := rfl

end Product
end Diagram
end Monodromy.PL

