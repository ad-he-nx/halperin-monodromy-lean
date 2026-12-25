module

public import ArbitraryMonodromy.RawExtract
public import ArbitraryMonodromy.FilteredCombine
public import ArbitraryMonodromy.SullivanStructure

@[expose] public section

/-! Expanding the even polynomial and exterior generators of a finite presentation. -/

noncomputable section
namespace Monodromy.PL.Raw
open scoped DirectSum
open MvPolynomial
variable {A : DGA ℚ} {ι : Type} {t : ι → ℕ} (P : A.Presentation t)
variable {n i j l : ℕ}
open Monodromy.Pure
variable {L : List (Od t)} {a : Od t} {k m r : ℤ}

def eqn (a : Od t) : S t × ℤ :=
  (poly P _ (A.d _ (P.x a.val)),(t a.val:ℤ)+1)

abbrev eqs (L : List (Od t)) := L.map (eqn P)

theorem degrees (L : List (Od t)) : Weights (wt t) (eqs P L) where
  positive a := by
    change 0 < (t a.val:ℤ)
    have := P.positive a.val
    omega
  even a := by
    unfold wt Closed.weights natural
    exact_mod_cast a.property
  homogeneous := by
    intro f hf
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    simpa only [eqn,Nat.cast_add,Nat.cast_one] using poly_homogeneous P (A.d _ (P.x a.val))
  degrees f hf := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    change 0 < (t a.val:ℤ)+1
    omega
  parity f hf := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
    change Even ((t a.val:ℤ)+1)
    exact_mod_cast a.property.add_odd (by decide : Odd (1:ℕ))

def build : ∀ L : List (Od t), space (eqs P L) →ₗ[ℚ] Total A
  | [] => (evaluate P).toLinearMap
  | a::L => (build L).coprod ((LinearMap.mul ℚ (Total A) (symbol P a.val)).comp (build L))

lemma build_pair (a : Od t) (L : List (Od t)) (x y : space (eqs P L)) :
    build P (a::L) (x,y) = build P L x + symbol P a.val * build P L y := rfl

lemma skip_build (h : a ∉ L) (x : space (eqs P L)) :
    build P L x ∈ skips P a.val := by
  induction L with
  | nil => exact skip_poly P a x
  | cons b L ih =>
    obtain ⟨u,v⟩ := x
    rw [build_pair]
    simp only [List.mem_cons,not_or] at h
    exact Submodule.add_mem _ (ih h.2 u) (skip_mul P (skip_gen P (fun he => h.1 (Subtype.ext he.symm))) (ih h.2 v))

theorem build_injective (h : L.Nodup) : Function.Injective (build P L) := by
  induction L with
  | nil => exact Function.LeftInverse.injective (augment_evaluate P)
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp h
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ hxy
    rw [build_pair] at hxy
    have e := congrArg (extract P a.val) hxy
    rw [map_add,(extract_pair P (skip_build P ha x)).1,(extract_pair P (skip_build P ha y)).2,
      zero_add,map_zero] at e
    rw [e,mul_zero,add_zero] at hxy
    have inj := (injective_iff_map_eq_zero _).mp (ih hL)
    rw [inj _ hxy,inj _ e]
    rfl

lemma scale_build (p : S t) (x : space (eqs P L)) :
    build P L (scale _ p x) = evaluate P p * build P L x := by
  induction L with
  | nil => exact map_mul (evaluate P) p x
  | cons a L ih =>
    obtain ⟨u,v⟩ := x
    have hc : symbol P a.val * evaluate P p = evaluate P p * symbol P a.val :=
      Subalgebra.mem_center_iff.mp
        (show evaluate P p ∈ Subalgebra.center ℚ (Total A) from
          (aeval (fun b : Ev t =>
            (⟨symbol P b.val,central A b.property _⟩ : Subalgebra.center ℚ (Total A))) p).property) _
    change build P (a::L) (scale _ p u,scale _ p v) = _
    rw [build_pair,build_pair,ih,ih,mul_add,← mul_assoc,hc,mul_assoc]

end Monodromy.PL.Raw

