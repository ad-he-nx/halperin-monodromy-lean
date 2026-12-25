module

public import ArbitraryMonodromy.LiftData

@[expose] public section

/-! Relative cochains on the lifts over a simplex and multiplication
on the left by the fundamental simplex cochain. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

def Relative (x : Lift π s n → V) : Prop :=
  ∀ a, ¬ Function.Surjective a.θ → x a = 0

def RelClosed (x : Lift π s n → V) : Prop :=
  Relative x ∧ d π s V n x = 0

def RelExact : {n : ℕ} → (Lift π s n → V) → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, Relative y ∧ d π s V n y = x

open Classical in
def baseCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (e : p+q=n) : (Lift π s q → V) →ₗ[k] (Lift π s n → V) where
  toFun x a := if a.θ.comp (front e) = OrderHom.id then x (a.face (back e)) else 0
  map_add' x y := by funext a; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext a; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

open Classical in
lemma baseCup_apply (e : p+q=n) (x : Lift π s q → V) (a : Lift π s n) :
    baseCup π s V e x a =
      if a.θ.comp (front e) = OrderHom.id then x (a.face (back e)) else 0 := rfl

lemma baseCup_relative (e : p+q=n) (x : Lift π s q → V) :
    Relative (baseCup π s V e x) := by
  intro a ha
  rw [baseCup_apply,ite_eq_right]
  exact fun h => ha (fun i => ⟨front e i,DFunLike.congr_fun h i⟩)

lemma d_d (x : Lift π s n → V) : d π s V (n+1) (d π s V n x) = 0 :=
  (D k π s).dd n (constant Unit V) x

lemma Relative.d_mem {x : Lift π s n → V} (hx : Relative x) : Relative (d π s V n x) := by
  intro a ha
  rw [d_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [hx _ (fun h => ha (fun i => by
    obtain ⟨v,hv⟩ := h i
    exact ⟨omitAt n j v,hv⟩)),smul_zero]

end Monodromy.Singular.Lift
