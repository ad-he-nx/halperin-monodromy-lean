module

public import ArbitraryMonodromy.Zariski
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! Regular functions on a split torus are Laurent polynomials in the
coordinates. Restricting them to the line through any two points gives
rational functions with no pole at either end. -/

noncomputable section
namespace Monodromy.Torus
open Polynomial Filter
universe u v w
variable {k : Type u} [Field k] {J : Type v} {G : Type w}

def laurent (k : Type u) [Field k] (J : Type v) : Subalgebra k ((J → kˣ) → k) :=
  Algebra.adjoin k {f | ∃ j : J, f = (fun x : J → kˣ => (x j : k)) ∨
    f = (fun x : J → kˣ => (((x j)⁻¹ : kˣ) : k))}

lemma laurent_zpow (j : J) (n : ℤ) :
    (fun x : J → kˣ => ((x j ^ n : kˣ) : k)) ∈ laurent k J := by
  cases n with
  | ofNat n =>
    have h : (fun x : J → kˣ => (x j : k)) ∈ laurent k J :=
      Algebra.subset_adjoin ⟨j,Or.inl rfl⟩
    convert (laurent k J).pow_mem h n using 1
  | negSucc n =>
    have h : (fun x : J → kˣ => ((x j)⁻¹ : kˣ) : (J → kˣ) → k) ∈ laurent k J :=
      Algebra.subset_adjoin ⟨j,Or.inr rfl⟩
    convert (laurent k J).pow_mem h (n+1) using 1

namespace Line
variable (x y : J → kˣ)

def segment (j : J) : k[X] := C (x j : k) + X * C ((y j : k) - (x j : k))

@[simp] lemma at_zero (j : J) : (segment x y j).eval 0 = (x j : k) := by simp [segment]
@[simp] lemma at_one (j : J) : (segment x y j).eval 1 = (y j : k) := by simp [segment]

lemma avoids {p : k[X]} (hp : p ≠ 0) : ∀ᶠ t : k in cofinite, p.eval t ≠ 0 := by
  rw [eventually_cofinite]
  simpa only [IsRoot.def,not_not] using finite_setOfPred_isRoot hp

open scoped Classical in
def path (t : k) (j : J) : kˣ :=
  if h : (segment x y j).eval t ≠ 0 then Units.mk0 _ h else 1

lemma path_eq (j : J) :
    ∀ᶠ t in cofinite, (path x y t j : k) = (segment x y j).eval t := by
  have hn : segment x y j ≠ 0 := fun h =>
    (x j).ne_zero ((at_zero x y j).symm.trans (by rw [h,eval_zero]))
  filter_upwards [avoids hn] with t ht
  simp [path,ht]

def Fraction (f : (J → kˣ) → k) : Prop :=
  ∃ p q : k[X], q.eval 0 ≠ 0 ∧ q.eval 1 ≠ 0 ∧
    p.eval 0 = f x * q.eval 0 ∧ p.eval 1 = f y * q.eval 1 ∧
    ∀ᶠ t in cofinite, p.eval t = f (path x y t) * q.eval t

theorem fraction {f : (J → kˣ) → k} (h : f ∈ laurent k J) : Fraction x y f := by
  induction h using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨j,rfl | rfl⟩ := hf
    · refine ⟨segment x y j,1,by simp,by simp,by simp,by simp,?_⟩
      filter_upwards [path_eq x y j] with t ht
      rw [eval_one,mul_one,ht]
    · refine ⟨1,segment x y j,by simp,by simp,by simp,by simp,?_⟩
      filter_upwards [path_eq x y j] with t ht
      rw [← ht,eval_one,Units.inv_mul]
  | algebraMap c =>
    exact ⟨C c,1,by simp,by simp,by simp,by simp,Eventually.of_forall fun _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,q,a,b,c,d,e⟩ := hf
    obtain ⟨r,s,a',b',c',d',e'⟩ := hg
    refine ⟨p*s + r*q,q*s,?_,?_,?_,?_,?_⟩
    · rw [eval_mul]; exact mul_ne_zero a a'
    · rw [eval_mul]; exact mul_ne_zero b b'
    · simp only [eval_add,eval_mul,c,c',Pi.add_apply]; ring
    · simp only [eval_add,eval_mul,d,d',Pi.add_apply]; ring
    · filter_upwards [e,e'] with t ht ht'
      simp only [eval_add,eval_mul,ht,ht',Pi.add_apply]
      ring
  | mul f g _ _ hf hg =>
    obtain ⟨p,q,a,b,c,d,e⟩ := hf
    obtain ⟨r,s,a',b',c',d',e'⟩ := hg
    refine ⟨p*r,q*s,?_,?_,?_,?_,?_⟩
    · rw [eval_mul]; exact mul_ne_zero a a'
    · rw [eval_mul]; exact mul_ne_zero b b'
    · simp only [eval_mul,c,c',Pi.mul_apply]; ring
    · simp only [eval_mul,d,d',Pi.mul_apply]; ring
    · filter_upwards [e,e'] with t ht ht'
      simp only [eval_mul,ht,ht',Pi.mul_apply]
      ring

end Line
end Monodromy.Torus
