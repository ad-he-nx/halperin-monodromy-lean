module

public import ArbitraryMonodromy.LiftShift

@[expose] public section

/-! An E₁ class assigns an absolute class to every simplex. On degenerate simplices it is zero. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData

namespace Shift
open Filtered
variable (h : Shift k π) {q : ℕ}

open Classical in
def extract (L : System k X) (s : Simplex X p) (q : ℕ) :
    (complex k π L).E 1 (p,q) →ₗ[k] H π s (L.obj (stalk s)) q :=
  if e : ExactDim s p then
    (h.equiv ⟨s,e⟩ L q).toLinearMap.comp (block π L p q ⟨s,e⟩)
  else 0

lemma extract_cell (c : Cell X p) (z : (complex k π L).E 1 (p,q)) :
    h.extract L c.val q z = h.equiv c L q (block π L p q c z) := by
  rw [extract,dite_eq_left c.property]
  rfl

lemma extract_deg (hs : ¬ExactDim s p) (z : (complex k π L).E 1 (p,q)) :
    h.extract L s q z = 0 := by
  rw [extract,dite_eq_right hs]
  rfl

def observed (s : Simplex X p) (z : (complex k π L).Z 1 (p,q)) :=
  observe π s L (p+q) z.val

lemma observed_degenerate (hs : ¬ExactDim s p) (z : (complex k π L).Z 1 (p,q)) :
    observed s z = 0 :=
  view_degenerate (((mem_F π).mp (memZ.mp z.property).1 (p+q)).1) hs

lemma observed_d (s : Simplex X p) (z : (complex k π L).Z 1 (p,q)) :
    d π s (L.obj (stalk s)) (p+q) (observed s z) = 0 := by
  unfold observed
  rw [← observe_diff]
  exact view_vanish (((mem_F π).mp (memZ.mp z.property).2 (p+q+1)).1)

lemma exact_neg {V : ModuleCat.{u} k} {x : Lift π s n → V} (hx : RelExact x) :
    RelExact (-x) := by
  cases n with
  | zero =>
    rw [RelExact] at *
    rw [hx,neg_zero]
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨-y,fun a ha => by rw [Pi.neg_apply,hy a ha,neg_zero],map_neg _ _⟩

lemma extract_spec (s : Simplex X p) (z : (complex k π L).Z 1 (p,q))
    (x : AbsCycles π s L q) :
    h.extract L s q ((complex k π L).cl 1 _ z) = (D k π s).toH q _ x ↔
      RelExact (observed s z - inflate π s L q x) := by
  by_cases hs : ExactDim s p
  · rw [extract,dite_eq_left hs]
    exact h.equiv_spec ⟨s,hs⟩ L q (restrictZ π L p q _ z) x
  · rw [extract_deg h hs,observed_degenerate hs,zero_sub,eq_comm,← h.ker]
    exact ⟨exact_neg,fun h => by simpa only [neg_neg] using exact_neg h⟩

end Shift

end Lift

end Monodromy.Singular
