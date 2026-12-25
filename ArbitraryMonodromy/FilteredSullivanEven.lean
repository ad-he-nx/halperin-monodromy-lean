module

public import ArbitraryMonodromy.FilteredSullivan

@[expose] public section

/-! Boundedness for the perturbation model and passage through an
even closed generator. -/

noncomputable section
namespace Monodromy.Sullivan
open CategoryTheory Module
universe u v
variable {k : Type u} [Field k]

namespace Complex
open Monodromy.Pure MvPolynomial
variable {ι : Type v} {w : ι → ℤ} {F : List (MvPolynomial ι k × ℤ)}

def ofPerturbation (P : Perturbation w F) : Complex.{u,max u v} k where
  obj n := ModuleCat.of k (columns w F n)
  d _ _ e := P.δ e
  square i j l e f x := by
    subst l
    exact P.δ_square e x

lemma exact_of_zero (P : Perturbation w F) (n : ℤ) (hs : Subsingleton (P.Group n)) :
    (ofPerturbation P).Exact n := by
  intro x hx
  exact (P.toH_zero ⟨x,hx⟩).mp (hs.elim _ _)

lemma zero_of_exact (P : Perturbation w F) (n : ℤ) (he : (ofPerturbation P).Exact n) :
    P.β n = 0 := by
  have H (a : P.Group n) : a = 0 := by
    obtain ⟨x,rfl⟩ := P.onto n a
    exact (P.toH_zero x).mpr (he x.val x.property)
  have : Subsingleton (P.Group n) := ⟨fun x y => (H x).trans (H y).symm⟩
  exact finrank_zero_of_subsingleton

theorem bounded_of_support [Fintype ι] (P : Perturbation w F)
    (hw : ∀ i, 0 < w i) (hs : (Function.support P.β).Finite) :
    (ofPerturbation P).Bounded := by
  obtain ⟨N,hN⟩ := hs.bddAbove
  refine ⟨N+1,fun n hn => ?_⟩
  have he : P.β n = 0 := Function.notMem_support.mp (fun h => by have := hN h; omega)
  have := Perturbation.columns_finite hw F n
  exact exact_of_zero P n (Module.finrank_zero_iff.mp he)

end Complex

variable {A B U : Complex.{u,v} k} {t i j m n : ℤ}

namespace Generator

lemma even_leibniz (G : Generator A B U t) (ht : Even t)
    (e : i+t=m) (f : j+t=n) (hi : i+1=j) (hm : m+1=n) (x : U.obj i) :
    A.d m n hm (G.incl i m e x) = G.incl j n f (U.d i j hi x) := by
  subst j n
  rw [G.leibniz,(Int.natAbs_even.mpr ht).neg_one_pow,one_smul]

lemma even_step (G : Generator A B A t) (ht : Even t)
    (hn : A.Exact n) (hm : A.Exact (n+1-t)) : B.Exact n := by
  intro x hx
  obtain ⟨a,rfl⟩ := G.surj n x
  have ha : G.q (n+1) (A.d n (n+1) rfl a) = 0 := by rw [G.chain,hx]
  obtain ⟨y,hy⟩ := G.lift_ker (sub_add_cancel _ t) ha
  have hz : A.d (n+1-t) (n+1-t+1) rfl y = 0 := by
    apply G.inj _ (n+1+1) (by omega)
    rw [← G.even_leibniz ht (sub_add_cancel _ t) _ rfl rfl y,hy,A.square,map_zero]
  obtain ⟨z,rfl⟩ := hm.lift (show (n-t)+1=n+1-t by omega) hz
  have hc : A.d n (n+1) rfl (a - G.incl (n-t) n (sub_add_cancel _ t) z) = 0 := by
    rw [map_sub,G.even_leibniz ht _ (sub_add_cancel _ t)
      (show n-t+1=n+1-t by omega) rfl z,hy,sub_self]
  obtain ⟨u,hu⟩ := hn _ hc
  refine ⟨G.q (n-1) u,?_⟩
  rw [← G.chain,hu,map_sub,G.q_incl,sub_zero]

theorem even (G : Generator A B A t) (ht : Even t) (h : A.Bounded) : B.Bounded := by
  obtain ⟨N,hN⟩ := h
  exact ⟨max N (N+t),fun n hn => G.even_step ht (hN n (by omega)) (hN _ (by omega))⟩

end Generator
end Monodromy.Sullivan
