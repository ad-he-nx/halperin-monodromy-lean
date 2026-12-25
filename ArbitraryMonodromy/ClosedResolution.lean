module

public import ArbitraryMonodromy.ClosedTower
public import ArbitraryMonodromy.FilteredHirsch

@[expose] public section

/-! Adjoining primitives for a regular sequence computes the homogeneous quotient. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable {A B : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {I : Ideal (MvPolynomial ι ℚ)} {L : List (MvPolynomial ι ℚ)}

theorem Presents.step (h : Presents f I) (pos : ∀ a, 0 < w a)
    (hi : GradedIdeal (weights w) I) (p : Poly w (n+1)) (hn : Odd n) (reg : RegularMod I p.val) :
    Presents (nextMap f p) (cut I p.val) where
  onto i y := by
    obtain ⟨x,rfl⟩ := DGA.single_surjective (image f _ p) hn (h.regular p reg) i y
    obtain ⟨q,rfl⟩ := h.onto i x
    exact ⟨q,rfl⟩
  exact_ideal {i} q := by
    change (DGA.single (image f _ p)).incl.mapH i (cls f i q) = 0 ↔ _
    by_cases hlt : i < n+1
    · rw [map_eq_zero_iff _ (DGA.single_injective (image f _ p) hn hlt)]
      exact (h.exact_ideal q).trans ⟨fun hq => le_cut _ _ hq,low pos hi p q hlt⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlt)
    rw [← LinearMap.mem_ker,DGA.single_kernel _ hn,LinearMap.mem_range]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := h.onto j x
      change A.cup _ _ (cls f _ p) (cls f j r) = cls f _ q at hx
      rw [← cls_prod] at hx
      apply cut_iff.mpr
      refine ⟨r.val, (h.exact_ideal (q - product w rfl p r)).mp ?_⟩
      rw [map_sub,hx,sub_self]
    · intro hq
      obtain ⟨r,hr⟩ := cut_high hi p q hq
      have hh := (h.exact_ideal (q - product w rfl p r)).mpr hr
      rw [map_sub,sub_eq_zero,cls_prod] at hh
      exact ⟨cls f j r,hh.symm⟩

def Equations (w : ι → ℕ) (L : List S) : Prop :=
  ∀ p ∈ L, ∃ n : ℕ, Odd n ∧ IsWeightedHomogeneous w p (n+1)

theorem Presents.resolve (h : Presents f I) (pos : ∀ a, 0 < w a)
    (hi : GradedIdeal (weights w) I) (E : Equations w L) (reg : RegularTail I L) :
    ∃ (B : DGA ℚ) (g : (free hw).Hom B), Tower f L g ∧ Presents g (Ideal.ofList L ⊔ I) := by
  induction L generalizing I A with
  | nil =>
    exact ⟨A,f,.nil _,by simpa using h⟩
  | cons p L ih =>
    obtain ⟨n,hn,hp⟩ := E p List.mem_cons_self
    let a : Poly w (n+1) := ⟨p,hp⟩
    obtain ⟨B,g,T,hg⟩ := ih (h.step pos hi a hn reg.1) (hi.cut (homogeneous a))
      (fun q hq => E q (List.mem_cons_of_mem _ hq)) reg.2
    exact ⟨B,g,.cons f a hn T,by rw [cut_list];exact hg⟩

theorem resolve (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a)
    (E : Equations w L) (reg : RegularTail ⊥ L) :
    ∃ (B : DGA ℚ) (g : (free hw).Hom B), Tower (DGA.Hom.id (free hw)) L g ∧
      Presents g (Ideal.ofList L) := by
  simpa only [sup_bot_eq] using (start hw).resolve pos (graded_bot _) E reg

end Monodromy.PL.Closed

