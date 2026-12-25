module

public import ArbitraryMonodromy.Pages
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
Pages of a decreasingly filtered cochain complex. The total space may
be the product of its homogeneous spaces. F p n is the subspace in
degree n and filtration at least p. This convention avoids transporting
terms between propositionally equal total degrees.
-/

noncomputable section
namespace Monodromy
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

structure Filtered (k : Type u) [Field k] where
  C : ModuleCat.{v} k
  d : C →ₗ[k] C
  F : ℤ → ℤ → Submodule k C
  square : ∀ x, d (d x) = 0
  mono : ∀ {p q n}, p ≤ q → F q n ≤ F p n
  differential : ∀ {p n x}, x ∈ F p n → d x ∈ F p (n+1)

namespace Filtered
variable (A : Filtered.{u,v} k)
abbrev Index := ℤ × ℤ
abbrev total (i : Index) := i.1 + i.2
abbrev shape (r : ℤ) := ComplexShape.up' ((r,1-r) : Index)
abbrev Rel (r : ℤ) (i j : Index) := i + (r,1-r) = j

def Z (r : ℤ) (i : Index) : Submodule k A.C :=
  A.F i.1 (total i) ⊓ (A.F (i.1+r) (total i + 1)).comap A.d

def B (r : ℤ) (i : Index) : Submodule k A.C :=
  A.F (i.1+1) (total i) ⊔ (A.F (i.1+1-r) (total i-1)).map A.d

def N (r : ℤ) (i : Index) : Submodule k (A.Z r i) :=
  (A.B r i).comap (A.Z r i).subtype

abbrev E (r : ℤ) (i : Index) := (A.Z r i) ⧸ (A.N r i)
def cl (r : ℤ) (i : Index) : A.Z r i →ₗ[k] A.E r i := (A.N r i).mkQ

variable {A} {r : ℤ} {i j : Index}

lemma memZ {x : A.C} : x ∈ A.Z r i ↔ x ∈ A.F i.1 (total i) ∧
    A.d x ∈ A.F (i.1+r) (total i+1) := Iff.rfl

lemma memB {x : A.C} : x ∈ A.B r i ↔ ∃ z ∈ A.F (i.1+1-r) (total i-1),
    x - A.d z ∈ A.F (i.1+1) (total i) := by
  constructor
  · intro h
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨z,hz,by simpa using hy⟩
  · rintro ⟨z,hz,he⟩
    exact Submodule.mem_sup.mpr ⟨_,he,_,⟨z,hz,rfl⟩,sub_add_cancel _ _⟩

lemma cl_zero (x : A.Z r i) : A.cl r i x = 0 ↔ x.val ∈ A.B r i :=
  Submodule.Quotient.mk_eq_zero _

lemma cl_eq (x y : A.Z r i) : A.cl r i x = A.cl r i y ↔ x.val - y.val ∈ A.B r i :=
  Submodule.Quotient.eq _

lemma repr (x : A.E r i) : ∃ z : A.Z r i, A.cl r i z = x :=
  Submodule.Quotient.mk_surjective _ x

lemma Rel.fst (h : Rel r i j) : i.1+r = j.1 := congrArg Prod.fst h
lemma Rel.degree (h : Rel r i j) : total i + 1 = total j := by
  rw [← h]
  simp [total]
  omega

lemma shift_mem {x : A.C} {p q n m : ℤ} (h : x ∈ A.F p n)
    (le : q ≤ p) (e : n = m) : x ∈ A.F q m := e ▸ A.mono le h

lemma dZ (h : Rel r i j) (x : A.Z r i) : A.d x.val ∈ A.Z r j := by
  refine memZ.mpr ⟨shift_mem (memZ.mp x.property).2 h.fst.ge h.degree,?_⟩
  rw [A.square]
  exact Submodule.zero_mem _

lemma dB (h : Rel r i j) {x : A.C} (hx : x ∈ A.B r i) : A.d x ∈ A.B r j := by
  obtain ⟨z,_,he⟩ := memB.mp hx
  have := h.fst
  have := h.degree
  exact memB.mpr ⟨_,shift_mem he (by omega) (by omega),
    by rw [map_sub,A.square,sub_zero,sub_self]; exact Submodule.zero_mem _⟩

variable (A)

def δ (h : Rel r i j) : A.E r i →ₗ[k] A.E r j :=
  (A.N r i).mapQ (A.N r j)
    ((A.d.comp (A.Z r i).subtype).codRestrict (A.Z r j) (dZ h))
    (fun _ hx => dB h hx)

lemma δ_cl (h : Rel r i j) (x : A.Z r i) :
    A.δ h (A.cl r i x) = A.cl r j ⟨A.d x.val,dZ h x⟩ := rfl

def arrow (r : ℤ) (i j : Index) : ModuleCat.of k (A.E r i) ⟶ ModuleCat.of k (A.E r j) :=
  if h : i + (r,1-r) = j then ModuleCat.ofHom (A.δ h) else 0

lemma arrow_eq (h : Rel r i j) : A.arrow r i j = ModuleCat.ofHom (A.δ h) := dite_eq_left h

def page (r : ℤ) : HomologicalComplex (ModuleCat.{v} k) (shape r) where
  X i := ModuleCat.of k (A.E r i)
  d := A.arrow r
  shape _ _ h := dite_eq_right h
  d_comp_d' i j l hij hjl := by
    rw [arrow_eq A hij,arrow_eq A hjl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := repr (A := A) (r := r) (i := i) x
    change A.δ hjl (A.δ hij (A.cl r i z)) = 0
    rw [δ_cl,δ_cl,cl_zero]
    simp only [A.square]
    exact Submodule.zero_mem _

end Filtered
end Monodromy
