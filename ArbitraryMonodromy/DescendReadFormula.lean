module

public import ArbitraryMonodromy.DescendReadCup
public import ArbitraryMonodromy.DescendReadD1
public import ArbitraryMonodromy.DescendReadNatural

@[expose] public section

/-! The calculation on nonnegative rows yields the full first-page
formula. Negative rows vanish both in the filtered complex and in
the coefficient system. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered Finset
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L L' : System k X}
    {p n m q i j : ℕ} {s : Simplex X p} {V W U : ModuleCat.{u} k}


namespace Calculation
variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (C : Calculation k π A) [∀ x, FiniteDimensional k (A x)]


open TensorProduct

omit [∀ x, FiniteDimensional k (A x)] in
lemma negative_coeff (L : System k X) (r : ℤ) (hr : r < 0)
    (x : FundamentalGroupoid X) (a : (C.F.row L r).obj x) : a = 0 := by
  change L.obj x ⊗[k] C.F.grade x r at a
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha,hb,zero_add]
  | tmul v w =>
    have bot : C.F.grade x r = ⊥ := by
      cases r with
      | ofNat n => exact (not_lt.mpr (Int.natCast_nonneg n) hr).elim
      | negSucc _ => rfl
    have hw : w = 0 := Subtype.ext (show w.val ∈ (⊥ : Submodule k (A x)) from bot ▸ w.property)
    rw [hw,TensorProduct.tmul_zero]

omit [∀ x, FiniteDimensional k (A x)] in
def negative (L : System k X) (r : ℤ) (hr : r < 0) : FirstRow π L (C.F.row L r) r where
  read _ := 0
  injective p := fun _ _ _ => (ModuleCat.isZero_iff_subsingleton.mp
    (quadrant π L 1 p r (.inr hr))).elim _ _
  image p x := by
    have hx : x = 0 := funext fun s => C.negative_coeff L r hr _ (x s)
    rw [hx]
    exact iff_of_true ⟨0,rfl⟩ ((Singular.data k X).normal_vanish (L := C.F.row L r) (n := p))
  chain _ _ := map_zero _

def row (L : System k X) : ∀ i : ℤ, FirstRow π L (C.F.row L i) i
  | .ofNat n => {
    read := fun p => C.read L p n
    injective := fun p => C.read_injective L p n
    image := fun _ x => C.read_image x
    chain := fun p => C.read_d L p n }
  | .negSucc n => C.negative L (.negSucc n) (by omega)

def formula : FirstFormula π C.F where
  row := C.row
  natural := by
    intro L M f i p x
    cases i with
    | ofNat n => exact C.read_natural f p n x
    | negSucc n => exact (map_zero _).symm

theorem multiplicative (rule : C.ProductRule) (gr : C.F.Graded) :
    C.formula.Multiplicative gr := by
  intro L M R c a b t i j l e f x y
  by_cases hi : i < 0
  · have hx : x = 0 := (ModuleCat.isZero_iff_subsingleton.mp
      (quadrant π L 1 a i (.inr hi))).elim _ _
    erw [hx,map_zero,LinearMap.zero_apply,map_zero,map_zero,map_zero,LinearMap.zero_apply,smul_zero]
  by_cases hj : j < 0
  · have hy : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp
      (quadrant π M 1 b j (.inr hj))).elim _ _
    erw [hy,map_zero,map_zero,map_zero,map_zero,smul_zero]
  obtain ⟨q,rfl⟩ : ∃ n : ℕ, (n : ℤ) = i := ⟨i.toNat,by omega⟩
  obtain ⟨r,rfl⟩ : ∃ n : ℕ, (n : ℤ) = j := ⟨j.toNat,by omega⟩
  have E : l = ↑(q+r) := by omega
  subst l
  exact C.read_cup rule gr c e x y

end Calculation
end Monodromy.Singular.Lift
