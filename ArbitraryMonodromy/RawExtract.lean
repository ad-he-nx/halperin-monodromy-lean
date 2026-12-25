module

public import ArbitraryMonodromy.RawProjection

@[expose] public section

/-! Coefficient extraction for an odd variable using its partial derivative. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}

def extractPart (a : ι) (i : ℕ) : A.obj i →ₗ[ℚ] Total A :=
  if h : t a ≤ i then (embed A (i-t a)).comp (P.partialAt a (by omega)) else 0

def extract (a : ι) : Total A →ₗ[ℚ] Total A :=
  DirectSum.toModule ℚ ℕ (Total A) (extractPart P a)

lemma extract_at (a : ι) (e : t a+n=i) (x : A.obj i) :
    extract P a (embed A i x) = embed A n (P.partialAt a e x) := by
  obtain rfl : n = i-t a := by omega
  rw [extract,embed,DirectSum.toModule_lof,extractPart,dite_eq_left (show t a ≤ i by omega)]
  rfl

def skips (a : ι) : Submodule ℚ (Total A) :=
  Submodule.span ℚ {y | ∃ (i : ℕ) (x : A.obj i), P.deriv a i x = 0 ∧ embed A i x = y}

variable {a : ι}

lemma skip_mono {x : A.obj i} (hx : P.deriv a i x = 0) : embed A i x ∈ skips P a :=
  Submodule.subset_span ⟨i,x,hx,rfl⟩

lemma skip_one (a : ι) : (1 : Total A) ∈ skips P a := by
  have ha := P.positive a
  exact skip_mono P (x := A.unit) (DGA.Shift.small A (t a) (by omega) _)

lemma skip_gen {b : ι} (h : b ≠ a) : symbol P b ∈ skips P a :=
  skip_mono P (P.deriv_other h)

lemma skip_mul {x y : Total A} (hx : x ∈ skips P a) (hy : y ∈ skips P a) :
    x*y ∈ skips P a := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h g => rw [add_mul]; exact Submodule.add_mem _ h g
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
  | mem x hx =>
    obtain ⟨i,x,hx,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h g => rw [mul_add]; exact Submodule.add_mem _ h g
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
    | mem y hy =>
      obtain ⟨j,y,hy,rfl⟩ := hy
      rw [embed_mul A rfl]
      apply skip_mono
      rw [P.deriv_prod,hx,hy,LinearMap.map_zero₂,LinearMap.map_zero₂,smul_zero,add_zero]

lemma extract_pair {x : Total A} (hx : x ∈ skips P a) :
    extract P a x = 0 ∧ extract P a (symbol P a * x) = x := by
  induction hx using Submodule.span_induction with
  | zero => rw [mul_zero,map_zero]; exact ⟨rfl,rfl⟩
  | add x y _ _ h g => rw [mul_add,map_add,map_add,h.1,g.1,h.2,g.2,add_zero];exact ⟨rfl,rfl⟩
  | smul c x _ h => rw [mul_smul_comm,map_smul,map_smul,h.1,h.2,smul_zero];exact ⟨rfl,rfl⟩
  | mem x hx =>
    obtain ⟨i,x,hx,rfl⟩ := hx
    constructor
    · by_cases h : t a ≤ i
      · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h
        rw [extract_at P a e.symm]
        have he : P.partialAt a e.symm x = 0 := by
          change P.deriv a i x n _ = _
          rw [hx]; rfl
        rw [he,map_zero]
      · rw [extract,embed,DirectSum.toModule_lof,extractPart,dite_eq_right h,LinearMap.zero_apply]
    · rw [embed_mul A rfl,extract_at P a rfl,P.partial_mul,hx,LinearMap.map_zero₂]
      simp

lemma skip_poly (a : Od t) (p : S t) : evaluate P p ∈ skips P a.val := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [evaluate_C]; exact Submodule.smul_mem _ _ (skip_one _ _)
  | add _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | mul_X _ b h =>
    rw [map_mul,evaluate_X]
    exact skip_mul P h (skip_gen P (fun he => (Nat.not_even_iff_odd.mpr a.property) (he ▸ b.property)))

end Monodromy.PL.Raw

