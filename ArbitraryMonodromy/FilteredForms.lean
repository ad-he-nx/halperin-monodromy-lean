module

public import ArbitraryMonodromy.FilteredDiagram
public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! A form assigns a cochain to each singular simplex compatibly
with all face inclusions. The differential and product are pointwise. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
open Singular LocalSystems
variable {A B : Diagram k} {p q r n i j : ℕ}
variable {X : Type} [TopologicalSpace X]

section
variable (A : Diagram k) (X : Type) [TopologicalSpace X]

def forms (n : ℕ) : Submodule k (∀ p : ℕ, Simplex X p → A.obj p n) where
  carrier := {x | ∀ {p q} (f : Face q p) (s : Simplex X p),
    A.res f n (x p s) = x q (s.comp (onDelta f.toOrderHom))}
  add_mem' := by
    intro x y hx hy p q f s
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,map_add,hx f,hy f]
  zero_mem' := fun _ _ => map_zero _
  smul_mem' := by
    intro a x hx p q f s
    rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,map_smul,hx f]

def D (n : ℕ) : A.forms X n →ₗ[k] A.forms X (n+1) where
  toFun x := ⟨fun p s => A.d p n (x.val p s),by
    unfold forms
    intro p q f s
    rw [A.res_d,x.property f]⟩
  map_add' x y := Subtype.ext (funext fun p => funext fun s => map_add _ _ _)
  map_smul' a x := Subtype.ext (funext fun p => funext fun s => map_smul _ _ _)

lemma D_apply (x : A.forms X n) (p : ℕ) (s : Simplex X p) :
    (A.D X n x).val p s = A.d p n (x.val p s) := rfl

def sections (n : ℕ) : ModuleCat.{0} k := ModuleCat.of k ↥(A.forms X n)

abbrev raw {n : ℕ} (x : A.sections X n) : A.forms X n := x

def secD (n : ℕ) : A.sections X n →ₗ[k] A.sections X (n+1) := A.D X n

def Z (n : ℕ) := LinearMap.ker (A.secD X n)

def incoming (n : ℕ) : A.sections X n →ₗ[k] A.Z X (n+1) :=
  (A.secD X n).codRestrict _ (fun x =>
    Subtype.ext (funext fun p => funext fun s => A.dd p n (x.val p s)))

def boundaries : ∀ n : ℕ, Submodule k (A.Z X n)
  | 0 => ⊥
  | n+1 => LinearMap.range (A.incoming X n)

abbrev H (n : ℕ) := A.Z X n ⧸ A.boundaries X n

def toH (n : ℕ) : A.Z X n →ₗ[k] A.H X n := (A.boundaries X n).mkQ

theorem onto (n : ℕ) : Function.Surjective (A.toH X n) :=
  (A.boundaries X n).mkQ_surjective

theorem kernel (n : ℕ) : LinearMap.ker (A.toH X n) = A.boundaries X n :=
  (A.boundaries X n).ker_mkQ

theorem zero_iff (z : A.Z X (n+1)) :
    A.toH X (n+1) z = 0 ↔ ∃ w, A.D X n w = z.val := by
  rw [← LinearMap.mem_ker, A.kernel, boundaries,LinearMap.mem_range]
  exact exists_congr fun _ => ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

lemma closed_at (z : A.Z X n) (p : ℕ) (s : Simplex X p) : A.d p n (z.val.val p s) = 0 :=
  congrFun (congrFun (congrArg Subtype.val (show A.D X n z.val = 0 from z.property)) p) s

end

namespace Product
variable (P : Product A) (X : Type) [TopologicalSpace X]

def times (i j n : ℕ) (e : i+j=n) : A.forms X i →ₗ[k] A.forms X j →ₗ[k] A.forms X n :=
  LinearMap.mk₂ k (fun x y => ⟨fun p s => P.mul p i j n e (x.val p s) (y.val p s),by
    unfold forms
    intro p q f s
    rw [P.natural,x.property f,y.property f]⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => map_add _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => map_smul _ _ _))

lemma leibniz_forms (x : A.forms X i) (y : A.forms X j) :
    A.D X (i+j) (P.times X i j (i+j) rfl x y) =
      P.times X (i+1) j (i+j+1) (by omega) (A.D X i x) y +
      (-1:k)^i • P.times X i (j+1) (i+j+1) (by omega) x (A.D X j y) :=
  Subtype.ext (funext fun p => funext fun s => P.leibniz _ _ _ (x.val p s) (y.val p s))

def secTimes (i j n : ℕ) (e : i+j=n) : A.sections X i →ₗ[k] A.sections X j →ₗ[k] A.sections X n :=
  P.times X i j n e

def cycles (i j n : ℕ) (e : i+j=n) : A.Z X i →ₗ[k] A.Z X j →ₗ[k] A.Z X n :=
  LinearMap.mk₂ k (fun x y => ⟨P.secTimes X i j n e x.val y.val,by
    subst n
    change A.D X _ (P.times X i j _ rfl (A.raw X x.val) (A.raw X y.val)) = 0
    rw [P.leibniz_forms X,show A.D X i (A.raw X x.val) = 0 from x.property,
      show A.D X j (A.raw X y.val) = 0 from y.property,LinearMap.map_zero₂,map_zero,smul_zero,add_zero]⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ (P.secTimes X i j n e) _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ (P.secTimes X i j n e) _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

end Product
end Diagram
end Monodromy.PL
