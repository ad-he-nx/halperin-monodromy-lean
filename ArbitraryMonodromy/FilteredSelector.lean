module

public import ArbitraryMonodromy.FilteredRelative
public import ArbitraryMonodromy.DescendNormalize
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! The fundamental cochain of a simplex and a choice of primitive,
the indicator of the face opposite its first vertex. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

open Classical in
def selector (k : Type u) [Field k] (π : ContinuousMap Y X) (s : Simplex X p)
    (θ : Fin (n+1) →o Fin (p+1)) (a : Lift π s n) : k :=
  if a.θ = θ then 1 else 0

lemma omit_inj (n i : ℕ) : Function.Injective (omitAt n i) := by
  intro x y he
  have eq := congrArg Fin.val he
  simp only [omit_val] at eq
  apply Fin.ext
  split_ifs at eq <;> omega

lemma lift_repeat {θ : Fin (n+2) →o Fin (p+1)} (hi : i ≤ n)
    (h : Repeats θ i hi) {j : ℕ} (hj : j < i ∨ i+1 < j ∧ j < n+2)
    {f : Fin (n+1) →o Fin (p+1)} (hf : Function.Injective f) :
    θ.comp (omitAt n j) ≠ f := by
  intro he
  subst f
  rcases hj with hj|hj
  · let a : Fin (n+1) := ⟨i-1,by omega⟩
    let b : Fin (n+1) := ⟨i,by omega⟩
    have ne : a ≠ b := fun eq => by
      have hh : i-1 = i := congrArg Fin.val eq
      omega
    apply ne
    apply hf
    have ha : omitAt n j a = ⟨i,by omega⟩ := Fin.ext (by
      simp only [omit_val,a]; split <;> omega)
    have hb : omitAt n j b = ⟨i+1,by omega⟩ := Fin.ext (by
      simp only [omit_val,b]; split <;> omega)
    change θ (omitAt n j a) = θ (omitAt n j b)
    rw [ha,hb]
    exact h
  · let a : Fin (n+1) := ⟨i,by omega⟩
    let b : Fin (n+1) := ⟨i+1,by omega⟩
    have ne : a ≠ b := fun eq => by
      have hh : i = i+1 := congrArg Fin.val eq
      omega
    apply ne
    apply hf
    have ha : omitAt n j a = ⟨i,by omega⟩ := Fin.ext (by
      simp only [omit_val,a]; split <;> omega)
    have hb : omitAt n j b = ⟨i+1,by omega⟩ := Fin.ext (by
      simp only [omit_val,b]; split <;> omega)
    change θ (omitAt n j a) = θ (omitAt n j b)
    rw [ha,hb]
    exact h

lemma omit_pair {θ : Fin (n+2) →o Fin (p+1)} (hi : i ≤ n)
    (h : Repeats θ i hi) : θ.comp (omitAt n i) = θ.comp (omitAt n (i+1)) := by
  calc
    _ = ((θ.comp (omitAt n i)).comp (repeatAt n i hi)).comp (omitAt n (i+1)) := by
      change _ = (θ.comp (omitAt n i)).comp ((repeatAt n i hi).comp (omitAt n (i+1)))
      rw [(cancel_repeat i hi).2]
      rfl
    _ = _ := by rw [factor_repeat h]

lemma d_selector_repeat (k : Type u) [Field k] {θ : Fin (n+1) →o Fin (p+1)}
    (ht : Function.Injective θ) (a : Lift π s (n+1)) (hi : i ≤ n)
    (h : Repeats a.θ i hi) :
    d π s (ModuleCat.of k k) n (selector k π s θ) a = 0 := by
  rw [d_apply]
  let f (j : ℕ) := if j < n+2 then selector k π s θ (a.face (omitAt n j)) else 0
  have he := Finset.sum_congr (s₁ := Finset.range (n+2)) (s₂ := Finset.range (n+2))
    rfl (fun j hj => congrArg (fun t : k => (-1:k)^j • t)
      (show selector k π s θ (a.face (omitAt n j)) = f j from (ite_eq_left (Finset.mem_range.mp hj)).symm))
  refine he.trans ?_
  apply sum_cancel_pair k i (n+1) (by omega) f
  · intro j hj
    rw [show f j = _ from ite_eq_left (by omega : j < n+2)]
    exact ite_eq_right (lift_repeat hi h (.inl hj) ht)
  · simp only [f,ite_eq_left (by omega : i < n+2),ite_eq_left (by omega : i+1 < n+2),
      selector,face,omit_pair hi h]
    rfl
  · intro j hj
    unfold f
    split
    · exact ite_eq_right (lift_repeat hi h (.inr ⟨hj,by assumption⟩) ht)
    · rfl

lemma d_identity (k : Type u) [Field k] (π : ContinuousMap Y X) (s : Simplex X p) :
    d π s (ModuleCat.of k k) p (selector k π s OrderHom.id) = 0 := by
  funext a
  obtain ⟨i,hi,hr⟩ := exists_repeat a.θ (Nat.lt_succ_self _)
  exact d_selector_repeat k Function.injective_id a hi hr

lemma omit_distinct (n i j : ℕ) (hi : i ≤ n+1) (hj : j ≤ n+1) (hne : i ≠ j) :
    omitAt n i ≠ omitAt n j := by
  intro he
  let a : Fin (n+1) := ⟨min i j,by omega⟩
  have h := congrArg Fin.val (DFunLike.congr_fun he a)
  simp only [omit_val,a] at h
  split_ifs at h <;> omega

lemma d_opposite (k : Type u) [Field k] (π : ContinuousMap Y X) (s : Simplex X (p+1))
    (i : ℕ) (hi : i ≤ p+1) :
    d π s (ModuleCat.of k k) p (selector k π s (omitAt p i)) =
      (-1 : k)^i • selector k π s OrderHom.id := by
  classical
  funext a
  by_cases ha : a.θ = OrderHom.id
  · rw [d_apply,Finset.sum_eq_single i]
    · simp [selector,face,ha]
    · intro j hj ne
      have hn : (a.face (omitAt p j)).θ ≠ omitAt p i := by
        change a.θ.comp _ ≠ _
        rw [ha]
        exact omit_distinct p j i (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi ne
      simp [selector,hn]
    · simp; omega
  · have hn : ¬ StrictMono a.θ := fun h => ha (OrderHom.ext _ _ h.eq_id)
    rw [Fin.strictMono_iff_lt_succ] at hn
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    have hr : Repeats a.θ j.val (Nat.le_of_lt_succ j.isLt) :=
      le_antisymm (a.θ.monotone (Fin.castSucc_le_succ j)) hj
    exact (d_selector_repeat k (omit_inj _ _) a _ hr).trans (by simp [selector,ha])

end Monodromy.Singular.Lift
