module

public import ArbitraryMonodromy.FilteredSullivanEven

@[expose] public section

/-! Killing a closed odd generator preserves bounded cohomology.
In high degrees the connecting map is surjective and preserves the
word filtration. Iterating from arbitrarily high degrees forces every
class into every filtration step, hence to zero. -/

noncomputable section
namespace Monodromy.Sullivan
open CategoryTheory Module
universe u v
variable {k : Type u} [Field k]
variable {A B U : Complex.{u,v} k} {t i j m n : ℤ}

/-- Every cohomology class in degree n admits a representative with
at least ℓ factors in each monomial. -/
def Words.Long (S : Words B) (n : ℤ) (ℓ : ℕ) : Prop :=
  ∀ x : B.obj n, B.d n (n+1) rfl x = 0 →
    ∃ y, x-B.d (n-1) n (sub_add_cancel n 1) y ∈ S.F n ℓ

namespace Generator

lemma odd_leibniz (G : Generator A B U t) (ht : Odd t)
    (e : i+t=m) (f : j+t=n) (hi : i+1=j) (hm : m+1=n) (x : U.obj i) :
    A.d m n hm (G.incl i m e x) = -G.incl j n f (U.d i j hi x) := by
  subst j n
  rw [G.leibniz,(Int.natAbs_odd.mpr ht).neg_one_pow,neg_one_smul]

variable (G : Generator A B B t) {R : Words A} {S : Words B}

lemma odd_step (ho : Odd t) (min : Minimal G R S)
    (e : n+t=m+1) (h : A.Exact (m+1)) {ℓ : ℕ} (far : S.Long m ℓ) :
    S.Long n ℓ := by
  intro x hx
  obtain ⟨a,ha⟩ := h.lift (m := m) rfl (G.incl_closed e hx)
  have hc : B.d m (m+1) rfl (G.q m a) = 0 := by rw [← G.chain,ha,G.q_incl]
  obtain ⟨u,hu⟩ := far _ hc
  obtain ⟨v,rfl⟩ := G.surj (m-1) u
  rw [← min.quotient] at hu
  obtain ⟨a',ha',he'⟩ := hu
  have hb : G.q m (a - A.d (m-1) m (sub_add_cancel _ _) v - a') = 0 := by
    rw [map_sub,map_sub,G.chain,he',sub_self]
  obtain ⟨z,hz⟩ := G.lift_ker (show n-1+t=m by omega) hb
  have H := congrArg (A.d m (m+1) rfl) hz
  rw [G.odd_leibniz ho _ e (sub_add_cancel n 1) rfl z,map_sub,map_sub,A.square,
    sub_zero,ha] at H
  refine ⟨-z,min.multiplication n (m+1) e ℓ _ ?_⟩
  rw [map_neg,sub_neg_eq_add,map_add,sub_eq_iff_eq_add'.mp H.symm,
    add_assoc,neg_add_cancel,add_zero]
  exact min.differential _ _ _ ha'

theorem odd (ho : Odd t) (ht : 1 < t) (min : Minimal G R S) (h : A.Bounded) :
    B.Bounded := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun n hn x hx => ?_⟩
  obtain ⟨ℓ,hℓ⟩ := S.stop n
  obtain ⟨M,hM⟩ := S.large ℓ
  have H (i : ℕ) : ∀ a : ℤ, N ≤ a → M ≤ a+i → S.Long a ℓ := by
    induction i with
    | zero =>
      intro a _ hi y _
      refine ⟨0,?_⟩
      rw [hM a (by omega)]
      exact Submodule.mem_top
    | succ i ih =>
      intro a ha hi
      exact G.odd_step ho min (show a+t=(a+t-1)+1 by omega)
        (hN _ (by omega)) (ih _ (by omega) (by omega))
  obtain ⟨y,hy⟩ := H (M-n).toNat n hn (by omega) x hx
  rw [hℓ,Submodule.mem_bot] at hy
  exact ⟨y,(sub_eq_zero.mp hy).symm⟩

end Generator
end Monodromy.Sullivan
