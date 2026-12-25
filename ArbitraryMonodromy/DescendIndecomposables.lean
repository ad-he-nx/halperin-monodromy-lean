module

public import ArbitraryMonodromy.DescendDGACup

@[expose] public section

/-! Indecomposables of a connected minimal differential graded algebra
in low degrees. If cohomology first occurs in positive degree n ≥ 2,
then through degree 2n−2 there can be neither products of two positive
classes nor nonzero differentials. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] (A : DGA k) {n m : ℕ}

def decomposable (n : ℕ) : Submodule k (A.obj n) :=
  Submodule.span k {z | ∃ (i j : ℕ) (e : i+j=n) (_ : 0 < i) (_ : 0 < j)
    (x : A.obj i) (y : A.obj j), A.mul i j n e x y = z}

abbrev Q (n : ℕ) := A.obj n ⧸ A.decomposable n

/-- The properties of a simply connected minimal model used here. -/
structure MinimalDifferential : Prop where
  degree_one : Subsingleton (A.obj 1)
  decomposes (i : ℕ) (hi : 0 < i) (x : A.obj i) : A.d i x ∈ A.decomposable (i+1)

lemma no_products (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.obj i))
    (hm : m < 2*n) : A.decomposable m = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  change A.mul i j m e x y = 0
  by_cases h : i < n
  · rw [(van i hi h).elim x 0,LinearMap.map_zero₂]
  · rw [(van j hj (by omega)).elim y 0,map_zero]

lemma vanish_from_Q (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.Q i))
    (i : ℕ) (hi : 0 < i) (hin : i < n) : Subsingleton (A.obj i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have bot := A.no_products (n := i) (m := i)
      (fun j hj hji => ih j hji hj (by omega)) (by omega)
    have hz (x : A.obj i) : x = 0 := by
      have h := (Submodule.Quotient.mk_eq_zero (A.decomposable i)).mp
        ((van i hi hin).elim (Submodule.Quotient.mk x) 0)
      rwa [bot,Submodule.mem_bot] at h
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma trivial_Q (i : ℕ) (h : Subsingleton (A.obj i)) : Subsingleton (A.Q i) := by
  exact (A.decomposable i).mkQ_surjective.subsingleton

namespace MinimalDifferential
variable {A} (h : A.MinimalDifferential)
include h

lemma closed (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.obj i))
    (h₁ : 0 < m) (h₂ : m+1 < 2*n) (x : A.obj m) : A.d m x = 0 := by
  have hx := h.decomposes m h₁ x
  rwa [A.no_products van h₂,Submodule.mem_bot] at hx

lemma no_boundaries (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.obj i))
    (h₁ : 0 < m) (h₂ : m+1 < 2*n) : A.boundaries (m+1) = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  exact (show A.incoming m x = 0 from Subtype.ext (h.closed van h₁ h₂ x))

def lowH (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.obj i))
    (h₁ : 2 ≤ m) (h₂ : m+1 < 2*n) : A.obj m ≃ₗ[k] A.H m := by
  let e := (LinearMap.id : A.obj m →ₗ[k] A.obj m).codRestrict (A.Z m)
    (fun x => h.closed van (by omega) h₂ x)
  have eb : Function.Bijective e :=
    ⟨fun x y he => congrArg Subtype.val he,fun z => ⟨z.val,Subtype.ext rfl⟩⟩
  have ei : Function.Injective (A.toH m) := by
    obtain ⟨l,rfl⟩ : ∃ l : ℕ, m = l+1 := ⟨m-1,by omega⟩
    rw [← LinearMap.ker_eq_bot,A.kernel,h.no_boundaries van (by omega) (by omega)]
  exact (LinearEquiv.ofBijective e eb).trans (LinearEquiv.ofBijective _ ⟨ei,A.onto m⟩)

def lowQ (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.obj i))
    (h₁ : 2 ≤ m) (h₂ : m+1 < 2*n) : A.Q m ≃ₗ[k] A.H m :=
  (LinearEquiv.ofBijective (A.decomposable m).mkQ
    ⟨by rw [←LinearMap.ker_eq_bot,Submodule.ker_mkQ,A.no_products van (by omega)],
      (A.decomposable m).mkQ_surjective⟩).symm.trans (h.lowH van h₁ h₂)

lemma vanish (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.H i))
    (i : ℕ) (hi : 0 < i) (hin : i < n) : Subsingleton (A.obj i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i = 1
    · subst i
      exact h.degree_one
    have := van i hi hin
    exact (h.lowH (n := i) (m := i)
      (fun j hj hji => ih j hji hj (by omega)) (by omega) (by omega)).injective.subsingleton

def low (van : ∀ i : ℕ, 0 < i → i < n → Subsingleton (A.H i))
    (h₁ : 2 ≤ m) (h₂ : m+1 < 2*n) : A.Q m ≃ₗ[k] A.H m :=
  h.lowQ (h.vanish van) h₁ h₂

end MinimalDifferential
end Monodromy.PL.DGA
