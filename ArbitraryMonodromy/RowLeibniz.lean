module

public import ArbitraryMonodromy.PageCups

@[expose] public section

/-! Transport the signed Leibniz rule from the actual pages to two
individual homogeneous inputs in base cohomology. -/

noncomputable section
namespace Monodromy.Serre
open CategoryTheory Module TensorProduct Pages Coefficients
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    {M N R : Rep.{u} k G}

variable {C : Base.{u,v,w} k G} {I : Identification P E C}

namespace Pairings
variable (U : Pairings I) (p : Projectors P) (h : Previous E n) (even : EvenRows E)

include even in
lemma on_even_page (c : Pair M N R) {a i b j t l : ℤ} (e : a+b = t) (f : i+j = l)
    (x : term E n M a i) (y : term E n N b j) :
    (I.second p).encode h R t l (U.cup n c e f x y) =
      C.cup (withFibre P c) a b t e ((I.second p).encode h M a i x) ((I.second p).encode h N b j y) := by
  rw [U.on_page]
  rcases Int.even_or_odd i with hi | hi
  · rw [sign,ite_eq_left (hi.mul_right b),one_smul]
  · have s := ModuleCat.isZero_iff_subsingleton.mp (propagate (even M a i (.inr hi)) n)
    rw [s.elim x 0,map_zero,map_zero,LinearMap.zero_apply,smul_zero]

lemma sign_add {a i : ℤ} (hi : Even i) : sign k (a+i) = sign k a := by
  have he : Even (a+i) ↔ Even a := by
    rw [Int.even_iff] at hi
    rw [Int.even_iff,Int.even_iff]
    omega
  simp only [sign,he]

include U even in
lemma rows (c : Pair M N R) {a i j : ℤ} (x : term E n M a i) (y : term E n N 0 j) :
    (I.second p).differential h a R (C.cup (withFibre P c) a 0 a (add_zero _)
      ((I.second p).encode h M a i x) ((I.second p).encode h N 0 j y)) =
    C.cup (withFibre P c) (a+number n) 0 (a+number n) (add_zero _)
      ((I.second p).differential h a M ((I.second p).encode h M a i x)) ((I.second p).encode h N 0 j y) +
    sign k a • C.cup (withFibre P c) a (0+number n) (a+number n) (by omega)
      ((I.second p).encode h M a i x) ((I.second p).differential h 0 N ((I.second p).encode h N 0 j y)) := by
  rcases Int.even_or_odd i with hi | hi
  · rw [← U.on_even_page p h even c (add_zero _) (rfl : i+j = i+j) x y, (I.second p).on_row,
      U.leibniz,map_add,map_smul,U.on_even_page p h even,U.on_even_page p h even,
      (I.second p).on_row,(I.second p).on_row,sign_add hi]
  · have s := ModuleCat.isZero_iff_subsingleton.mp (propagate (even M a i (.inr hi)) n)
    rw [s.elim x 0]
    simp only [map_zero,LinearMap.zero_apply,smul_zero,add_zero]

end Pairings
end Monodromy.Serre
