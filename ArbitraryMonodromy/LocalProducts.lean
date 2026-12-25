module

public import ArbitraryMonodromy.Formula

@[expose] public section

/-! Cup product compatibility for local systems on the base. In the
page-two formula both inputs and the target are the individual rows.
Transport to the fundamental group and the full algebra is proved below. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) {x y z : FundamentalGroupoid X}

variable {F} {C : Cohomology.{u,v,w} k X} {E : Sequence.{u,v,w} k X} {I : Formula F E C}

structure Products (I : Formula F E C) (gr : F.Graded) where
  cup : ∀ n {M N R} (_ : Pair M N R) {a i b j t l : ℤ}, a+b = t → i+j = l →
    term E.obj n M a i →ₗ[k] term E.obj n N b j →ₗ[k] term E.obj n R t l
  second : ∀ {M N R} (c : Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E.obj 0 M a i) (y : term E.obj 0 N b j),
    (I.iso R t l).hom.hom (cup 0 c e f x y) =
      Serre.sign k (i*b) • C.cup (Fibre.pair gr c f) a b t e
        ((I.iso M a i).hom.hom x) ((I.iso N b j).hom.hom y)
  next : ∀ {n} (h : Quiet E.obj n) {M N R} (c : Pair M N R)
      {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E.obj (n+1) M a i) (y : term E.obj (n+1) N b j),
    (step h R t l).hom.hom (cup (n+1) c e f x y) =
      cup n c e f ((step h M a i).hom.hom x) ((step h N b j).hom.hom y)
  leibniz : ∀ n {M N R} (c : Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E.obj n M a i) (y : term E.obj n N b j),
    d E.obj n R t l (cup n c e f x y) =
      cup n c (show (a+number n)+b = t+number n by omega)
        (show (i+(1-number n))+j = l+(1-number n) by omega) (d E.obj n M a i x) y +
      Serre.sign k (a+i) • cup n c (show a+(b+number n) = t+number n by omega)
        (show i+(j+(1-number n)) = l+(1-number n) by omega) x (d E.obj n N b j y)

variable [PathConnectedSpace X] {gr : F.Graded}

theorem extend_quiet {n : ℕ} (h : Quiet (restricted b E) n) : Quiet E.obj n := by
  intro L a i
  have he := zero_of_iso (E.mapIso (restore b L)) (number n) (ge_two n)
    (a,i) (a+number n,i+(1-number n)) (h.all (stalk b L) _ _)
  rw [d,he,ModuleCat.hom_zero]

def Products.based (U : Products I gr) : Serre.Pairings (I.based b) where
  cup n _ _ _ c := U.cup n (associatedPair b c)
  second := by
    intro M N R c a i d j t l e f x y
    rw [I.based_embed b,I.based_embed b,I.based_embed b]
    change ((C.H t).map (F.toTotal b R l)).hom
        ((I.iso (system b R) t l).hom.hom (U.cup 0 (associatedPair b c) e f x y)) =
      Serre.sign k (i*d) • C.cup (associatedPair b (Serre.withFibre (F.action b) c)) a d t e
        (((C.H a).map (F.toTotal b M i)).hom ((I.iso (system b M) a i).hom.hom x))
        (((C.H d).map (F.toTotal b N j)).hom ((I.iso (system b N) d j).hom.hom y))
    rw [U.second,map_smul,C.cup_natural (Fibre.square b gr c f)]
  next := by
    intro n h M N R c a i d j t l e f x y
    exact U.next (extend_quiet b h) (associatedPair b c) e f x y
  leibniz := by
    intro n M N R c a i d j t l e f x y
    exact U.leibniz n (associatedPair b c) e f x y

end Monodromy.LocalSystems
