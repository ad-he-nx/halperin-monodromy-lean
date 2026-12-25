module

public import ArbitraryMonodromy.FilteredDeckRead
public import ArbitraryMonodromy.SingularGeneratorSeed

@[expose] public section

/-! Prepending the first vertex contracts the unnormalized cochains of
a representable simplicial set. Hence its rational forms are acyclic
above degree zero. -/

noncomputable section
namespace Monodromy.PL.Shape
open LocalSystems LocalSystems.SimplexData Finset
variable {n p : ℕ}

namespace StandardCells

def up (f : Fin (n+1) →o Fin (p+1)) : Fin (n+2) →o Fin (p+1) where
  toFun := Fin.cons (α := fun _ => Fin (p+1)) 0 f
  monotone' := by
    intro a b h
    cases a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      cases b using Fin.cases with
      | zero => exact (not_lt_of_ge h (Fin.succ_pos a)).elim
      | succ b => exact f.monotone (Fin.succ_le_succ_iff.mp h)

lemma up_zero (f : Fin (n+1) →o Fin (p+1)) : up f 0 = 0 := rfl
lemma up_succ (f : Fin (n+1) →o Fin (p+1)) (i : Fin (n+1)) : up f i.succ = f i := rfl

lemma up_tail (f : (standard p).obj n) :
    (standard p).face (up f) (omitAt n 0) = f := by
  apply OrderHom.ext
  funext i
  change up f (Standard.dropFace n 0 i) = _
  rw [Standard.drop_zero]; rfl

lemma up_face (f : (standard p).obj (n+1)) (j : ℕ) :
    (standard p).face (up f) (omitAt (n+1) (j+1)) =
      up ((standard p).face f (omitAt n j)) := by
  apply OrderHom.ext
  funext i
  change up f (Standard.dropFace (n+1) (j+1) i) = up _ i
  cases i using Fin.cases with
  | zero => rw [Standard.drop_keep]; rfl
  | succ i =>
    rw [Standard.drop_succ]
    rfl

lemma closed_zero (x : (standard p).Z 0) (f : (standard p).obj 0) :
    x.val f = x.val (Standard.vertex p).toOrderHom := by
  have he : (standard p).d 0 x.val (up f) = 0 :=
    congrFun (show (standard p).d 0 x.val = 0 from x.property) _
  have hv : (standard p).face (up f) (omitAt 0 1) = (Standard.vertex p).toOrderHom := by
    apply OrderHom.ext
    funext i
    change up f (Standard.dropFace 0 1 i) = _
    rw [show i = 0 by omega,Standard.drop_keep]
    rfl
  erw [d_apply] at he
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,up_tail,hv,pow_zero,one_smul,
    pow_one,neg_one_smul,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

lemma exact_next (x : (standard p).Z (n+1)) :
    (standard p).d n (fun f => x.val (up f)) = x.val := by
  funext f
  have he : (standard p).d (n+1) x.val (up f) = 0 :=
    congrFun (show (standard p).d (n+1) x.val = 0 from x.property) _
  erw [d_apply,sum_range_succ' (n := n+2)] at he
  simp only [up_face,pow_succ,mul_neg_one,neg_smul,sum_neg_distrib,up_tail,pow_zero,one_smul] at he
  erw [d_apply]
  exact neg_add_eq_zero.mp he

lemma vanish (p n : ℕ) : Subsingleton ((standard p).H (n+1)) := by
  have h (x : (standard p).H (n+1)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (standard p).D.onto _ _ x
    exact ((standard p).D.zero_iff z).mpr ⟨_,exact_next z⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end StandardCells

def aug (A : Shape) (v : A.obj 0) : A.forms.obj 0 →ₗ[ℚ] ℚ :=
  (DGA.contract Cylinder.cone 0).aug.comp ((A.evaluate v).map 0)

lemma aug_unit (A : Shape) (v : A.obj 0) : A.aug v A.forms.unit = 1 :=
  (DGA.contract Cylinder.cone 0).aug_unit

lemma unit_ne (A : Shape) (v : A.obj 0) : A.forms.unit ≠ 0 := by
  intro h
  have e := A.aug_unit v
  rw [h,map_zero] at e
  exact zero_ne_one e

theorem standard_vanish (p n : ℕ) : Subsingleton ((standard p).forms.H (n+1)) := by
  have := StandardCells.vanish p n
  exact ((standard p).equiv (n+1)).injective.subsingleton

theorem standard_constants (p : ℕ) (z : (standard p).forms.Z 0) :
    ∃ c : ℚ, z.val = c • (standard p).forms.unit := by
  let A := standard p
  let u : A.forms.Z 0 := ⟨A.forms.unit,A.forms.closed⟩
  let t := (A.D.zeroEquiv (Singular.constant Unit (ModuleCat.of ℚ ℚ))).symm.toLinearMap.comp
    ((A.equiv 0).toLinearMap.comp (A.forms.toH 0))
  have hi : Function.Injective t := (A.D.zeroEquiv _).symm.injective.comp
    ((A.equiv 0).injective.comp A.forms.zero_injective)
  let v : A.obj 0 := (Standard.vertex p).toOrderHom
  have hn : (show ℚ from (t u).val v) ≠ 0 := by
    intro h
    have hu : t u = 0 := Subtype.ext (funext fun f =>
      (StandardCells.closed_zero (t u) f).trans h)
    exact unit_ne A v (congrArg Subtype.val (hi (hu.trans (map_zero _).symm)))
  let c := (show ℚ from (t z).val v) / (show ℚ from (t u).val v)
  refine ⟨c,congrArg Subtype.val (show z = c • u from hi ?_)⟩
  rw [map_smul]
  apply Subtype.ext
  funext f
  change (show ℚ from (t z).val f) = c * (show ℚ from (t u).val f)
  exact (StandardCells.closed_zero (t z) f).trans
    ((div_mul_cancel₀ (show ℚ from (t z).val v) hn).symm.trans (congrArg (c * ·) (StandardCells.closed_zero (t u) f).symm))

theorem standard_connected (p : ℕ) : (standard p).forms.SimplyConnected :=
  ⟨unit_ne _ (Standard.vertex p).toOrderHom,standard_constants p,standard_vanish p 0⟩

theorem standard_seed (p : ℕ) : (standard p).forms.seedMap.QuasiIso := by
  intro n
  cases n with
  | zero => exact ((standard p).forms.seed_through (standard_connected p)).1 _ (by omega)
  | succ n =>
    have h := (standard p).forms.seed_trivial (Nat.succ_pos n)
    exact ⟨fun x y _ => h.allEq x y,fun y => ⟨0,(standard_vanish p n).allEq _ y⟩⟩

end Monodromy.PL.Shape
