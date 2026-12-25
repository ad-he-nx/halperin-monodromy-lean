module

public import ArbitraryMonodromy.FilteredFundamental

@[expose] public section

/-! Alexander–Whitney multiplication on simplicial lifts. -/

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
variable {r q j : ℕ} {V W U : ModuleCat.{u} k}

def aw (π : C(Y,X)) (s : Simplex X p) {V W U : ModuleCat.{u} k}
    (B : V →ₗ[k] W →ₗ[k] U) {a b n : ℕ} (e : a+b=n) :
    (Lift π s a → V) →ₗ[k] (Lift π s b → W) →ₗ[k] (Lift π s n → U) :=
  (data k π s).cup (UCT.pair Unit B) a b n e

lemma aw_apply (B : V →ₗ[k] W →ₗ[k] U) (e : a+b=n)
    (x : Lift π s a → V) (y : Lift π s b → W) (z : Lift π s n) :
    aw π s B e x y z = B (x (z.face (front e))) (y (z.face (back e))) := rfl

lemma d_aw (B : V →ₗ[k] W →ₗ[k] U) (e : a+b=n)
    (x : Lift π s a → V) (y : Lift π s b → W) :
    d π s U n (aw π s B e x y) =
      aw π s B (show a+1+b=n+1 by omega) (d π s V a x) y +
      (-1:k)^a • aw π s B (show a+(b+1)=n+1 by omega) x (d π s W b y) :=
  (data k π s).leibniz (UCT.pair Unit B) e x y

end Lift

end Monodromy.Singular
