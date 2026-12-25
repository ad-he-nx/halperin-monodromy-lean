module

public import ArbitraryMonodromy.FilteredEdge

@[expose] public section

/-! Under collapse the image of the geometric restriction to all fibres
is already the image of column zero on the second page. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}


open Pages

lemma embed_identify {s : ℤ} (e : r+1 = s) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (a : ((complex k π L).sc r (ind n)).f = 0)
    (b : ((complex k π L).sc r (ind n)).g = 0)
    (x : (complex k π L).E s (ind n)) :
    embed π (r := r) (by omega) L n ((complex k π L).identify _ e hr hs a b x) =
      embed π (r := s) (by omega) L n x := by
  subst s
  obtain ⟨z,rfl⟩ := Filtered.repr x
  rw [identify_cl]
  rfl

lemma embed_step {m : ℕ} (h : Quiet (sequence k π).obj m)
    (x : (complex k π L).E (number (m+1)) (ind n)) :
    embed π (r := number m) (by unfold number; omega) L n ((step h L 0 n).hom.hom x) =
      embed π (r := number (m+1)) (by unfold number; omega) L n x :=
  embed_identify π (by unfold number; omega) (ge_two m) (ge_two (m+1))
    (h.all L _ _) (h.all L _ _) x

lemma embed_survives (h : Collapse (sequence k π).obj)
    (L : System k X) (n m : ℕ) :
    LinearMap.range (embed π (r := 2) (by decide) L n) ≤
      LinearMap.range (embed π (r := number m) (by unfold number; omega) L n) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    intro x hx
    obtain ⟨w,rfl⟩ := ih hx
    have q : Quiet (sequence k π).obj m := by
      intro N a b
      rw [Pages.d,h,ModuleCat.hom_zero]
    obtain ⟨y,rfl⟩ := (step q L 0 n).toLinearEquiv.surjective w
    exact ⟨y,(embed_step π q y).symm⟩

theorem edge_of_collapse (h : Collapse (sequence k π).obj) (L : System k X) (n : ℕ) :
    LinearMap.range (restriction π L n) = LinearMap.range (embed π (r := 2) (by decide) L n) := by
  apply le_antisymm (restrict_le π _ L n)
  exact (embed_survives π h L n n).trans
    (edge π (r := number n) (by unfold number; omega) L n (by unfold number; omega)).le

end Monodromy.Singular.Vertical
