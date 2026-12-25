module

public import ArbitraryMonodromy.FilteredShift

@[expose] public section

/-! Cup product with the indicator of a simplex operator on the right.
The Leibniz sign on the connecting cocycle is the degree of the
class on the lifts. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

open Classical in
def rightFaceCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (θ : Fin (m+1) →o Fin (p+1)) (e : q+m=n) :
    (Lift π s q → V) →ₗ[k] (Lift π s n → V) where
  toFun x a := if a.θ.comp (back e) = θ then x (a.face (front e)) else 0
  map_add' x y := by funext a; simp only [Pi.add_apply]; split <;> simp
  map_smul' c x := by funext a; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

open Classical in
lemma rightFaceCup_apply (θ : Fin (m+1) →o Fin (p+1)) (e : q+m=n)
    (x : Lift π s q → V) (a : Lift π s n) :
    rightFaceCup π s V θ e x a =
      if a.θ.comp (back e) = θ then x (a.face (front e)) else 0 := rfl

def rightCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (e : q+p=n) : (Lift π s q → V) →ₗ[k] (Lift π s n → V) :=
  rightFaceCup π s V OrderHom.id e

open Classical in
lemma rightCup_apply (e : q+p=n) (x : Lift π s q → V) (a : Lift π s n) :
    rightCup π s V e x a =
      if a.θ.comp (back e) = OrderHom.id then x (a.face (front e)) else 0 := rfl

lemma rightCup_relative (e : q+p=n) (x : Lift π s q → V) :
    Relative (rightCup π s V e x) := by
  intro a ha
  rw [rightCup_apply,ite_eq_right]
  exact fun h => ha (fun i => ⟨back e i,DFunLike.congr_fun h i⟩)

def rightWeightedCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (e : q+m=n) : (Lift π s q → V) →ₗ[k] (Lift π s m → k) →ₗ[k] (Lift π s n → V) :=
  (data k π s).cup (UCT.pair Unit (LinearMap.lsmul k V).flip) q m n e

lemma rightWeightedCup_apply (e : q+m=n) (x : Lift π s q → V) (w : Lift π s m → k)
    (a : Lift π s n) :
    rightWeightedCup π s V e x w a = w (a.face (back e)) • x (a.face (front e)) := rfl

lemma rightWeightedCup_selector (θ : Fin (m+1) →o Fin (p+1)) (e : q+m=n)
    (x : Lift π s q → V) :
    rightWeightedCup π s V e x (selector k π s θ) = rightFaceCup π s V θ e x := by
  funext a
  rw [rightWeightedCup_apply,rightFaceCup_apply]
  simp only [selector,face]
  split <;> simp_all

lemma d_rightWeightedCup (e : q+m=n) (x : Lift π s q → V) (w : Lift π s m → k) :
    d π s V n (rightWeightedCup π s V e x w) =
      rightWeightedCup π s V (show q+1+m=n+1 by omega) (d π s V q x) w +
      (-1 : k)^q • rightWeightedCup π s V (show q+(m+1)=n+1 by omega) x
        (d π s (ModuleCat.of k k) m w) :=
  (data k π s).leibniz (UCT.pair Unit (LinearMap.lsmul k V).flip) e x w

lemma d_rightCup (e : q+p=n) (x : Lift π s q → V) :
    d π s V n (rightCup π s V e x) =
      rightCup π s V (show q+1+p=n+1 by omega) (d π s V q x) := by
  have he := d_rightWeightedCup e x (selector k π s OrderHom.id)
  rw [d_identity,map_zero,smul_zero,add_zero,rightWeightedCup_selector,
    rightWeightedCup_selector] at he
  exact he

theorem rightCup_closed (e : q+p=n) {x : Lift π s q → V} (hx : d π s V q x = 0) :
    RelClosed (rightCup π s V e x) :=
  ⟨rightCup_relative e x,by rw [d_rightCup,hx,map_zero]⟩

lemma d_first_rightFaceCup (e : q+p=n) {t : Simplex X (p+1)}
    {x : Lift π t q → V} (hx : d π t V q x = 0) :
    d π t V n (rightFaceCup π t V (omitAt p 0) e x) =
      (-1 : k)^q • rightCup π t V (show q+(p+1)=n+1 by omega) x := by
  have he := d_rightWeightedCup e x (selector k π t (omitAt p 0))
  rw [hx,map_zero,LinearMap.zero_apply,zero_add,d_opposite k π t 0 (Nat.zero_le _),
    pow_zero,one_smul,rightWeightedCup_selector,rightWeightedCup_selector] at he
  exact he

end Monodromy.Singular.Lift
