module

public import ArbitraryMonodromy.FilteredCollapse

@[expose] public section

/-! In a first-quadrant filtered complex supported on rows zero and
one at E₂, the only possible differential is d₂. Vanishing of a total
cohomology group implies exactness on that diagonal. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module Pages
universe u v
variable {k : Type u} [Field k] {A : Filtered.{u,v} k} {r : ℤ} {i j l : Index}

lemma exact_of_next (h : Rel r i j) (g : Rel r j l) (hz : Subsingleton (A.E (r+1) j))
    (x : A.E r j) (hx : A.δ g x = 0) : ∃ y, A.δ h y = x := by
  obtain ⟨z,rfl⟩ := lift_cycle g x hx
  exact (lift_boundary h z).mpr ((cl_zero z).mp (hz.elim _ _))

def TwoRows (A : Filtered.{u,v} k) : Prop :=
  ∀ p q : ℤ, q ≠ 0 → q ≠ 1 → Subsingleton (A.E 2 (p,q))

namespace TwoRows
variable (h : A.TwoRows)
include h

lemma outside (p q : ℤ) (hq : q ≠ 0) (h1 : q ≠ 1) (hr : 2 ≤ r) :
    Subsingleton (A.E r (p,q)) := by
  let E : Family.{u,0,v} k Unit := fun _ => A.sequence 2
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = number n := ⟨(r-2).toNat,by unfold number; omega⟩
  have he : IsZero (term E 0 () p q) :=
    ModuleCat.isZero_iff_subsingleton.mpr (h p q hq h1)
  exact ModuleCat.isZero_iff_subsingleton.mp (propagate he n)

lemma backwards (p q : ℤ) (hq : q = 0 ∨ q = 1) (hr : 3 ≤ r)
    (hz : Subsingleton (A.E (r+1) (p,q))) : Subsingleton (A.E r (p,q)) := by
  have he : Rel r (p-r,q-(1-r)) (p,q) := sumIndex (by omega) (by omega)
  have he' : Rel r (p,q) (p+r,q+(1-r)) := rfl
  have hs := h.outside (p-r) (q-(1-r)) (by omega) (by omega) (show 2 ≤ r by omega)
  have ht := h.outside (p+r) (q+(1-r)) (by omega) (by omega) (show 2 ≤ r by omega)
  have van (x : A.E r (p,q)) : x = 0 := by
    obtain ⟨y,rfl⟩ := exact_of_next he he' hz x (ht.elim _ _)
    rw [hs.elim y 0,map_zero]
  exact ⟨fun x y => (van x).trans (van y).symm⟩

lemma third (p q : ℤ) (hq : q = 0 ∨ q = 1) (hb : A.Bounded)
    {T : ModuleCat.{v} k} (W : A.Abutment (p+q) T) (ht : Subsingleton T) :
    Subsingleton (A.E 3 (p,q)) := by
  have step (n : ℕ) (hz : Subsingleton (A.E (3+n) (p,q))) :
      Subsingleton (A.E 3 (p,q)) := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      apply ih
      apply h.backwards p q hq (by omega)
      rwa [show 3 + (n:ℤ) + 1 = 3 + ↑(n+1) by omega]
  let n := p.toNat + q.toNat
  have hs : Stable (3+n) (p,q) := by unfold Stable n; simp only; omega
  apply step n
  exact (W.convergence hb hs).injective.subsingleton

lemma surj (p t : ℤ) (hp : p+2 = t)
    (hz : Subsingleton (A.E 3 (t,0))) :
    Function.Surjective (A.δ (r := 2) (i := (p,1)) (j := (t,0)) (sumIndex hp rfl)) := by
  intro x
  have ht := h (t+2) (-1) (by decide) (by decide)
  exact exact_of_next _ (show Rel 2 (t,0) (t+2,-1) from rfl) hz x (ht.elim _ _)

lemma inj (p t : ℤ) (hp : p+2 = t)
    (hz : Subsingleton (A.E 3 (p,1))) :
    Function.Injective (A.δ (r := 2) (i := (p,1)) (j := (t,0)) (sumIndex hp rfl)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : Rel 2 (p-2,2) (p,1) := sumIndex (by omega) rfl
  obtain ⟨y,rfl⟩ := exact_of_next he _ hz x hx
  rw [(h (p-2) 2 (by decide) (by decide)).elim y 0,map_zero]

end TwoRows
end Monodromy.Filtered
