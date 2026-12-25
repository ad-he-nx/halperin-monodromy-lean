module

public import ArbitraryMonodromy.FilteredPerturbParity

@[expose] public section

/-! Graded cochains, bounded cohomology and the extension obtained by
killing a closed generator. For an even generator the source of the
inclusion is the original complex. For an odd generator the source is
the quotient by that generator. -/

noncomputable section
namespace Monodromy.Sullivan
open CategoryTheory Module
universe u v
variable {k : Type u} [Field k]

structure Complex (k : Type u) [Field k] where
  obj (n : ℤ) : ModuleCat.{v} k
  d (i j : ℤ) (e : i+1=j) : obj i →ₗ[k] obj j
  square (i j l : ℤ) (e : i+1=j) (f : j+1=l) (x : obj i) : d j l f (d i j e x) = 0

variable {A B U : Complex.{u,v} k} {t i j m n : ℤ}

namespace Complex
variable (A : Complex.{u,v} k)

def Exact (n : ℤ) : Prop :=
  ∀ x : A.obj n, A.d n (n+1) rfl x = 0 → ∃ y, A.d (n-1) n (sub_add_cancel n 1) y = x

def Bounded : Prop := ∃ N : ℤ, ∀ n ≥ N, A.Exact n

lemma Exact.lift {A : Complex.{u,v} k} (h : A.Exact n) (e : m+1=n)
    {x : A.obj n} (hx : A.d n (n+1) rfl x = 0) : ∃ y, A.d m n e y = x := by
  obtain ⟨y,hy⟩ := h x hx
  have em : m = n-1 := by omega
  subst m
  exact ⟨y,hy⟩

end Complex

/-- The subspaces of words with at least j factors. -/
structure Words (A : Complex.{u,v} k) where
  F (n : ℤ) (j : ℕ) : Submodule k (A.obj n)
  large : ∀ j, ∃ N : ℤ, ∀ n ≥ N, F n j = ⊤
  stop : ∀ n, ∃ j, F n j = ⊥

/-- Exact sequence obtained by killing a closed generator of degree t.
The kernel map is multiplication by the generator. -/
structure Generator (A B U : Complex.{u,v} k) (t : ℤ) where
  q (n : ℤ) : A.obj n →ₗ[k] B.obj n
  incl (m n : ℤ) (e : m+t=n) : U.obj m →ₗ[k] A.obj n
  surj (n : ℤ) : Function.Surjective (q n)
  inj (m n : ℤ) (e : m+t=n) : Function.Injective (incl m n e)
  exact (m n : ℤ) (e : m+t=n) : LinearMap.range (incl m n e) = LinearMap.ker (q n)
  chain (m n : ℤ) (e : m+1=n) (x : A.obj m) :
    q n (A.d m n e x) = B.d m n e (q m x)
  leibniz (m n : ℤ) (e : m+t=n) (x : U.obj m) :
    A.d n (n+1) rfl (incl m n e x) =
      (-1:k)^t.natAbs • incl (m+1) (n+1) (by omega) (U.d m (m+1) rfl x)

/-- In an odd-generator extension, minimality raises word length by
one and multiplication by the generator raises it by exactly one. -/
structure Minimal (G : Generator A B B t) (R : Words A) (S : Words B) : Prop where
  differential (n : ℤ) (j : ℕ) (x : A.obj n) : x ∈ R.F n j →
    A.d n (n+1) rfl x ∈ R.F (n+1) (j+1)
  quotient (n : ℤ) (j : ℕ) : (R.F n j).map (G.q n) = S.F n j
  multiplication (m n : ℤ) (e : m+t=n) (j : ℕ) (x : B.obj m) :
    G.incl m n e x ∈ R.F n (j+1) → x ∈ S.F m j

namespace Generator
variable (G : Generator A B U t)

lemma q_incl (e : m+t=n) (x : U.obj m) : G.q n (G.incl m n e x) = 0 := by
  rw [← LinearMap.mem_ker,← G.exact m n e]
  exact LinearMap.mem_range_self _ x

lemma lift_ker (e : m+t=n) {x : A.obj n} (hx : G.q n x = 0) :
    ∃ y, G.incl m n e y = x := by
  rw [← LinearMap.mem_range,G.exact]
  exact hx

lemma incl_closed (e : m+t=n) {x : U.obj m} (hx : U.d m (m+1) rfl x = 0) :
    A.d n (n+1) rfl (G.incl m n e x) = 0 := by
  rw [G.leibniz,hx,map_zero,smul_zero]

end Generator
end Monodromy.Sullivan
