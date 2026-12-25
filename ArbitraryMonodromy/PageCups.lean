module

public import ArbitraryMonodromy.BaseCohomology

@[expose] public section

/-! Cup products on actual spectral sequence terms. The two equality
arguments merely specify reassociations of the integral bidegrees. -/

noncomputable section
namespace Monodromy.Serre
open CategoryTheory Module TensorProduct Pages Coefficients
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    {M N R : Rep.{u} k G}

variable {C : Base.{u,v,w} k G} {I : Identification P E C}

def sign (k : Type*) [Field k] (i : ℤ) : k := if Even i then 1 else -1

/-- Pairings of spectral sequences. The page-two formula uses the ordinary
Koszul sign, the base cup product, and fibre multiplication. The transition
law is only needed when the preceding page has zero differential. -/
structure Pairings (I : Identification P E C) where
  cup : ∀ n {M N R} (_ : Pair M N R) {a i b j t l : ℤ}, a+b = t → i+j = l →
    term E n M a i →ₗ[k] term E n N b j →ₗ[k] term E n R t l
  second : ∀ {M N R} (c : Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E 0 M a i) (y : term E 0 N b j),
    (I.embed R t l).hom (cup 0 c e f x y) =
      sign k (i*b) • C.cup (withFibre P c) a b t e
        ((I.embed M a i).hom x) ((I.embed N b j).hom y)
  next : ∀ {n} (h : Quiet E n) {M N R} (c : Pair M N R)
      {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E (n+1) M a i) (y : term E (n+1) N b j),
    (step h R t l).hom.hom (cup (n+1) c e f x y) =
      cup n c e f ((step h M a i).hom.hom x) ((step h N b j).hom.hom y)
  leibniz : ∀ n {M N R} (c : Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
      (x : term E n M a i) (y : term E n N b j),
    d E n R t l (cup n c e f x y) =
      cup n c (show (a+number n)+b = t+number n by omega)
        (show (i+(1-number n))+j = l+(1-number n) by omega) (d E n M a i x) y +
      sign k (a+i) • cup n c (show a+(b+number n) = t+number n by omega)
        (show i+(j+(1-number n)) = l+(1-number n) by omega) x (d E n N b j y)

namespace Pairings
variable (U : Pairings I)

theorem transport (h : Previous E n) (c : Pair M N R)
    {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
    (x : term E n M a i) (y : term E n N b j) :
    (back E R t l n h).hom.hom (U.cup n c e f x y) =
      U.cup 0 c e f ((back E M a i n h).hom.hom x) ((back E N b j n h).hom.hom y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back,back,back,Iso.trans_hom,Iso.trans_hom,Iso.trans_hom,ModuleCat.hom_comp,
      ModuleCat.hom_comp,ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,U.next,ih]

lemma on_page (p : Projectors P) (h : Previous E n) (c : Pair M N R)
    {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
    (x : term E n M a i) (y : term E n N b j) :
    (I.second p).encode h R t l (U.cup n c e f x y) =
      sign k (i*b) • C.cup (withFibre P c) a b t e
        ((I.second p).encode h M a i x) ((I.second p).encode h N b j y) := by
  simp only [SecondPage.encode,LinearMap.comp_apply,U.transport]
  exact U.second c e f _ _

end Pairings
end Monodromy.Serre
