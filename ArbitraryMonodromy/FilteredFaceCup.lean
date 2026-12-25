module

public import ArbitraryMonodromy.FilteredRelative

@[expose] public section

/-! Cup product with the indicator of a simplex operator. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

open Classical in
def faceCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (θ : Fin (m+1) →o Fin (p+1)) (e : m+q=n) :
    (Lift π s q → V) →ₗ[k] (Lift π s n → V) where
  toFun x a := if a.θ.comp (front e) = θ then x (a.face (back e)) else 0
  map_add' x y := by funext a; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext a; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

open Classical in
lemma faceCup_apply (θ : Fin (m+1) →o Fin (p+1)) (e : m+q=n)
    (x : Lift π s q → V) (a : Lift π s n) :
    faceCup π s V θ e x a =
      if a.θ.comp (front e) = θ then x (a.face (back e)) else 0 := rfl

end Monodromy.Singular.Lift
