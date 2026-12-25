module

public import ArbitraryMonodromy.LiftRead
public import ArbitraryMonodromy.FirstProduct

@[expose] public section

/-! The local cup comparison in terms of absolute cohomology on one simplex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    {N R : System k X}

namespace Lift

namespace Calculation
variable (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)] {p q : ℕ}
open SimplexData
def prodZ {r t j : ℕ} (c : LocalSystems.Pair L M R) (e : p+r=t)
    (x : (complex k π L).Z 1 (p,q)) (y : (complex k π M).Z 1 (r,j)) :
    (complex k π R).Z 1 (t,↑(q+j)) :=
  (pairing π k c).onZ 1 (FirstFormula.sumNat e (Int.natCast_add q j).symm) x y

def ProductRule : Prop :=
  ∀ {L M R : System k X} {p q r t j : ℕ} (c : LocalSystems.Pair L M R) (e : p+r=t)
    (s : Simplex X t), ExactDim s t →
    ∀ (x : (complex k π L).Z 1 (p,q)) (y : (complex k π M).Z 1 (r,j))
      (u : AbsCycles π s L q) (v : AbsCycles π s M j),
    RelExact (subC π s (front e) (L.obj (stalk s)) (p+q) (observe π s L (p+q) x.val) -
      baseCup π (s.comp (onDelta (front e))) (L.obj (stalk s)) rfl
        (subC π s (front e) (L.obj (stalk s)) q u.val)) →
    RelExact (subC π s (back e) (M.obj (stalk s)) (r+j) (observe π s M (r+j) y.val) -
      baseCup π (s.comp (onDelta (back e))) (M.obj (stalk s)) rfl
        (subC π s (back e) (M.obj (stalk s)) j v.val)) →
    C.sh.extract R s (q+j) ((complex k π R).cl 1 _ (prodZ c e x y)) =
      (-1:k)^(q*r) • cup π s (c.bil (stalk s)) ((D k π s).toH q _ u) ((D k π s).toH j _ v)

end Calculation
end Lift

end Monodromy.Singular
