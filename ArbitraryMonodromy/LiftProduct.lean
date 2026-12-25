module

public import ArbitraryMonodromy.LiftBoxCup
public import ArbitraryMonodromy.DescendReadFormula

@[expose] public section

/-! Identify the product on E₁, including the Koszul sign on the base. -/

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

lemma observe_totalCup {a b t m : ℕ} (s : Simplex X m) (e : a+b=t)
    (c : LocalSystems.Pair L M R)
    (x : (totalCochains k π).Total L) (y : (totalCochains k π).Total M) :
    observe π s R t ((totalCochains k π).totalCup c a b x y) =
      aw π s (c.bil (stalk s)) e (observe π s L a x) (observe π s M b y) := by
  erw [CochainData.totalCup_apply _ c e]
  change view π s R t ((totalCochains k π).pack R t _ t) = _
  erw [CochainData.pack_same]
  exact funext fun z => view_cup c e (x a) (y b) z

lemma observed_prod {r t j : ℕ} (c : LocalSystems.Pair L M R) (e : p+r=t)
    (s : Simplex X t) (x : (complex k π L).Z 1 (p,q)) (y : (complex k π M).Z 1 (r,j)) :
    Shift.observed s (prodZ c e x y) =
      aw π s (c.bil (stalk s)) (show (p+q)+(r+j)=t+(q+j) by omega)
        (observe π s L (p+q) x.val) (observe π s M (r+j) y.val) := by
  change observe π s R (t+(q+j))
    ((totalCochains k π).totalCup c (↑p+↑q) (↑r+↑j) x.val y.val) = _
  rw [← Int.natCast_add,← Int.natCast_add]
  exact observe_totalCup s _ c x.val y.val

theorem product_rule : C.ProductRule := by
  intro L M R p q r t j c e s _ x y u v hx hy
  let z : AbsCycles π s R (q+j) :=
    (D k π s).cycleCup (UCT.pair Unit (c.bil (stalk s))) q j (q+j) rfl u v
  change _ = (-1:k)^(q*r) • (D k π s).toH (q+j) _ z
  rw [← map_smul,C.sh.extract_spec,observed_prod,map_smul]
  exact signed_cup (C.B.faceIso C.ha (L.obj (stalk s))) (c.bil (stalk s)) e
    (u := u.val) (v := v.val) u.property v.property hx hy

theorem product_law (gr : C.F.Graded) : C.formula.Multiplicative gr :=
  C.multiplicative C.product_rule gr

end Calculation
end Lift

end Monodromy.Singular
