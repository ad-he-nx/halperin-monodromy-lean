module

public import ArbitraryMonodromy.FilteredFaceCup
public import ArbitraryMonodromy.FilteredSelector
public import ArbitraryMonodromy.DescendLiftMap

@[expose] public section

/-! Cup product with a simplex cochain and a closed cochain on the
lifts. Its differential is determined by the simplex cochain. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

def weightedCup (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k)
    (e : m+q=n) : (Lift π s m → k) →ₗ[k] (Lift π s q → V) →ₗ[k] (Lift π s n → V) :=
  (data k π s).cup (UCT.pair Unit (LinearMap.lsmul k V)) m q n e

lemma weightedCup_apply (e : m+q=n) (w : Lift π s m → k) (x : Lift π s q → V)
    (a : Lift π s n) :
    weightedCup π s V e w x a = w (a.face (front e)) • x (a.face (back e)) := rfl

lemma weightedCup_selector (θ : Fin (m+1) →o Fin (p+1)) (e : m+q=n) :
    weightedCup π s V e (selector k π s θ) = faceCup π s V θ e := by
  apply LinearMap.ext
  intro x
  funext a
  rw [weightedCup_apply,faceCup_apply]
  simp only [selector,face]
  split <;> simp_all

lemma d_weightedCup (e : m+q=n) (w : Lift π s m → k) (x : Lift π s q → V) :
    d π s V n (weightedCup π s V e w x) =
      weightedCup π s V (show m+1+q=n+1 by omega) (d π s (ModuleCat.of k k) m w) x +
      (-1 : k)^m • weightedCup π s V (show m+(q+1)=n+1 by omega) w (d π s V q x) :=
  (data k π s).leibniz (UCT.pair Unit (LinearMap.lsmul k V)) e w x

lemma d_baseCup (e : p+q=n) (x : Lift π s q → V) :
    d π s V n (baseCup π s V e x) =
      (-1 : k)^p • baseCup π s V (show p+(q+1)=n+1 by omega) (d π s V q x) := by
  have he := d_weightedCup e (selector k π s OrderHom.id) x
  rw [d_identity,map_zero,LinearMap.zero_apply,zero_add,
    weightedCup_selector,weightedCup_selector] at he
  exact he

theorem baseCup_closed (e : p+q=n) {x : Lift π s q → V} (hx : d π s V q x = 0) :
    RelClosed (baseCup π s V e x) :=
  ⟨baseCup_relative e x,by rw [d_baseCup,hx,map_zero,smul_zero]⟩

theorem d_faceCup (e : p+q=n) (i : ℕ) (hi : i ≤ p+1)
    {s : Simplex X (p+1)} {x : Lift π s q → V} (hx : d π s V q x = 0) :
    d π s V n (faceCup π s V (omitAt p i) e x) =
      (-1 : k)^i • baseCup π s V (show p+1+q=n+1 by omega) x := by
  have he := d_weightedCup e (selector k π s (omitAt p i)) x
  rw [hx,map_zero,smul_zero,add_zero,d_opposite k π s i hi,map_smul,
    LinearMap.smul_apply,weightedCup_selector,weightedCup_selector] at he
  exact he

end Monodromy.Singular.Lift
