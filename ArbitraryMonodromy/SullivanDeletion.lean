module

public import ArbitraryMonodromy.FilteredSullivan

@[expose] public section

/-! A finite generator deletion argument for the polynomial part of a minimal model. -/

noncomputable section
namespace Monodromy.Sullivan
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
variable {A B : Complex.{u,v} k} {t : ℤ} {I : Ideal (MvPolynomial ι k)}

/-- Polynomial projection at the step deleting an even generator.
The projection kills boundaries and multiplication by that generator
projects to multiplication by its variable. -/
structure PolynomialPart (G : Generator A B A t) (I : Ideal S) (i : ι) where
  proj (n : ℤ) : A.obj n →ₗ[k] (S ⧸ I)
  boundary (m n : ℤ) (e : m+1=n) (x : A.obj m) : proj n (A.d m n e x) = 0
  unit : A.obj 0
  closed : A.d 0 1 rfl unit = 0
  one : proj 0 unit = 1
  variable_mul (m n : ℤ) (e : m+t=n) (x : A.obj m) :
    proj n (G.incl m n e x) = Ideal.Quotient.mk I (X i) * proj m x

namespace PolynomialPart
variable {G : Generator A B A t} {i : ι} (P : PolynomialPart G I i)

include P in
lemma power (j : ℕ) :
    ∃ x : A.obj (j*t), A.d (j*t) (j*t+1) rfl x = 0 ∧
      P.proj _ x = Ideal.Quotient.mk I (X i ^ j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero,map_one]
    exact ⟨P.unit,P.closed,P.one⟩
  | succ j ih =>
    obtain ⟨x,hx,he⟩ := ih
    have e : (j:ℤ)*t+t = (↑(j+1):ℤ)*t := by rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨G.incl _ _ e x,G.incl_closed e hx,?_⟩
    rw [P.variable_mul,he,← map_mul,pow_succ']

include P in
theorem nilpotent (ht : 0 < t) (h : A.Bounded) : ∃ n : ℕ, X i ^ n ∈ I := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨x,hx,he⟩ := P.power N.toNat
  have le : N ≤ (N.toNat:ℤ)*t :=
    (Int.self_le_toNat N).trans (le_mul_of_one_le_right (by omega) (by omega))
  obtain ⟨y,hy⟩ := hN _ le x hx
  refine ⟨N.toNat,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [← he,← hy,P.boundary]

end PolynomialPart

/-- Deleting the generators of a simply connected minimal model.
The even step also sets a polynomial variable to zero. The odd
step leaves the existing polynomial quotient unchanged. -/
inductive Deletion : Complex.{u,v} k → Ideal S → Prop
  | done {A : Complex.{u,v} k} {I : Ideal S} (empty : ∀ i, X i ∈ I) : Deletion A I
  | even {A B : Complex.{u,v} k} {I : Ideal S} {t : ℤ} {i : ι} (G : Generator A B A t) (ht : 1 < t) (par : Even t)
      (P : PolynomialPart G I i) (next : Deletion B (cut I (X i))) : Deletion A I
  | odd {A B : Complex.{u,v} k} {I : Ideal S} {t : ℤ} (G : Generator A B B t) (ht : 1 < t) (par : Odd t)
      {U : Words A} {V : Words B} (minimal : Minimal G U V) (next : Deletion B I) : Deletion A I

theorem nilpotent_lift {R : Type*} [CommRing R] {J : Ideal R} {x y : R}
    (hx : ∃ m : ℕ, x ^ m ∈ J) (hy : ∃ n : ℕ, y ^ n ∈ cut J x) :
    ∃ l : ℕ, y ^ l ∈ J := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  obtain ⟨a,ha⟩ := cut_iff.mp hn
  have he := Ideal.Quotient.eq.mpr ha
  refine ⟨n*m,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [pow_mul,map_pow,he,map_mul,mul_pow,← map_pow,Ideal.Quotient.eq_zero_iff_mem.mpr hm,zero_mul]


end Monodromy.Sullivan
