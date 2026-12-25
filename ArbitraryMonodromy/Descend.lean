module

public import ArbitraryMonodromy.DescendCup

@[expose] public section

/-! Extend nonnegative local cohomology by zero, obtaining the entire
coefficient interface used in the simultaneous collapse theorem. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


def H : ℤ → (System k X ⥤ ModuleCat.{w} k)
  | .ofNat n => D.natH n
  | .negSucc _ => (CategoryTheory.Functor.const _).obj (ModuleCat.of k PUnit.{w+1})

lemma negative (a : ℤ) (ha : a < 0) (L : System k X) : Subsingleton ((D.H a).obj L) := by
  cases a with
  | ofNat a => exact (not_lt.mpr (Int.natCast_nonneg _) ha).elim
  | negSucc a => exact (inferInstance : Subsingleton PUnit.{w+1})

instance H_additive (a : ℤ) : (D.H a).Additive where
  map_add {L M f g} := by
    cases a with
    | ofNat n => exact (D.natH n).map_add
    | negSucc n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact fun _ => (D.negative _ (by omega) M).elim _ _

def intCup (c : Pair L M N) : ∀ (a b t : ℤ), a+b=t →
    (D.H a).obj L →ₗ[k] (D.H b).obj M →ₗ[k] (D.H t).obj N
  | .ofNat a, .ofNat b, .ofNat t, e => D.natCup c a b t (Int.ofNat.inj e)
  | _, _, _, _ => 0

lemma intCup_left (c : Pair L M N) (a : ℤ) (u : Global L) (x : (D.H a).obj M) :
    D.intCup c 0 a a (zero_add a) (D.sectionClass u) x = ((D.H a).map (c.left u)).hom x := by
  cases a with
  | ofNat n => exact D.natCup_left c n u x
  | negSucc n => exact (D.negative _ (by omega) N).elim _ _

lemma intCup_right (c : Pair L M N) (a : ℤ) (x : (D.H a).obj L) (v : Global M) :
    D.intCup c a 0 a (add_zero a) x (D.sectionClass v) = ((D.H a).map (c.right v)).hom x := by
  cases a with
  | ofNat n => exact D.natCup_right c n x v
  | negSucc n => exact (D.negative _ (by omega) N).elim _ _

lemma intCup_natural {c : Pair L M N} {L' M' N' : System k X} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'} (sq : Square c d f g h)
    (a b t : ℤ) (e : a+b=t) (x : (D.H a).obj L) (y : (D.H b).obj M) :
    ((D.H t).map h).hom (D.intCup c a b t e x y) =
      D.intCup d a b t e (((D.H a).map f).hom x) (((D.H b).map g).hom y) := by
  cases a with
  | negSucc n =>
    rw [(D.negative _ (by omega) L).elim x 0,map_zero,LinearMap.zero_apply,map_zero,map_zero,
      map_zero,LinearMap.zero_apply]
  | ofNat a =>
    cases b with
    | negSucc n =>
      rw [(D.negative _ (by omega) M).elim y 0,map_zero,map_zero,map_zero,map_zero]
    | ofNat b =>
      cases t with
      | negSucc n => cases e
      | ofNat t => exact D.natCup_natural a b t (Int.ofNat.inj e) sq x y

/-- Cochain data determine cohomology with the cup laws used in the
local-system collapse proof. All integer degrees are allowed. -/
def cohomology : Cohomology.{u,v,w} k X where
  H := D.H
  additive a := D.H_additive a
  cl u := D.sectionClass u
  natural f x := D.section_natural f x
  cup c := D.intCup c
  left_unit c := D.intCup_left c
  right_unit c := D.intCup_right c
  cup_natural s := D.intCup_natural s

/-- A criterion for degree-zero cohomology to be exactly global sections. -/
theorem cl_bijective (L : System k X)
    (hs : Function.Bijective (D.sectionCycle (L := L))) :
    Function.Bijective (D.cohomology.cl (M := L)) :=
  (D.zeroEquiv L).bijective.comp hs

end Monodromy.LocalSystems.CochainData
