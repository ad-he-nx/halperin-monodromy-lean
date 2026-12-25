module

public import ArbitraryMonodromy.RowLeibniz

@[expose] public section

/-! Sum the homogeneous Leibniz identities and apply the degree-zero
evaluation laws of the base cup product. -/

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

include U even in
lemma columns (c : Pair M N R) (a : ℤ)
    (x : Col P C.H a M) (y : Col P C.H 0 N) :
    (I.second p).differential h a R (C.cup (withFibre P c) a 0 a (add_zero _) x y) =
      C.cup (withFibre P c) (a+number n) 0 (a+number n) (add_zero _)
        ((I.second p).differential h a M x) y +
      sign k a • C.cup (withFibre P c) a (0+number n) (a+number n) (by omega)
        x ((I.second p).differential h 0 N y) := by
  rw [← (I.second p).rebuild M h a x,← (I.second p).rebuild N h 0 y]
  simp only [map_sum, LinearMap.sum_apply,Finset.smul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact U.rows p h even c _ _

include U even in
theorem products : Nonempty (Products (I.second p) h) := by
  refine ⟨{
    cupD := fun a _ _ _ c => sign k a • C.cup (withFibre P c) a (0+number n) (a+number n) (by omega)
    cupD_zero := ?_
    leibniz := ?_
  }⟩
  · intro M N R c u y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,sign,ite_eq_left Even.zero,one_smul]
    exact C.left_unit (withFibre P c) _ u y
  · intro a M N R c x v
    have e := U.columns p h even c a x (C.cl v)
    rw [C.right_unit,C.right_unit] at e
    exact e

end Pairings
end Monodromy.Serre
