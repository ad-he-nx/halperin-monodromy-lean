module

public import ArbitraryMonodromy.BarComplex

/-! The cone is indexed from zero, with the target term in degree n−1. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open CategoryTheory
variable {i j k n : ℕ}

namespace Cx
variable {X Y Z W : Cx}

namespace Map
variable (f : X.Map Y)

def coneObj {X Y : Cx} : ℕ → ModuleCat.{0} ℚ
  | 0 => X.obj 0
  | n+1 => ModuleCat.of ℚ (X.obj (n+1) × Y.obj n)

-- The type of the cone depends on both complexes, but not on the map.
def coneD : ∀ i, coneObj (X:=X) (Y:=Y) i →ₗ[ℚ] coneObj (X:=X) (Y:=Y) (i+1)
  | 0 => (X.d 0).prod (f.app 0)
  | n+1 =>
    ((X.d (n+1)).comp (LinearMap.fst ℚ _ _)).prod
      (((f.app (n+1)).comp (LinearMap.fst ℚ _ _)) -
       ((Y.d n).comp (LinearMap.snd ℚ _ _)))

def cone : Cx where
  obj := coneObj (X:=X) (Y:=Y)
  d := f.coneD
  dd i x := by
    cases i with
    | zero => exact Prod.ext (X.dd _ x) (sub_eq_zero.mpr (f.comm _ x))
    | succ i =>
      change X.obj (i+1) × Y.obj i at x
      exact Prod.ext (X.dd _ x.1) (show f.app _ (X.d _ x.1) -
        Y.d _ (f.app _ x.1 - Y.d _ x.2) = 0 by rw [map_sub,Y.dd,sub_zero,f.comm,sub_self])

lemma cone_zero (x : X.obj 0) :
    f.cone.d 0 x = 0 ↔ X.d 0 x = 0 ∧ f.app 0 x = 0 :=
  Prod.mk.injEq _ _ _ _ |>.to_iff

lemma cone_cycle (x : X.obj (n+1)) (y : Y.obj n) :
    f.cone.d (n+1) (x,y) = 0 ↔ X.d (n+1) x = 0 ∧ f.app (n+1) x = Y.d n y :=
  ⟨fun h => ⟨congrArg Prod.fst h,sub_eq_zero.mp (congrArg Prod.snd h)⟩,
    fun h => Prod.ext h.1 (sub_eq_zero.mpr h.2)⟩

lemma cone_bd (x : X.obj (n+1)) (y : Y.obj n) :
    f.cone.bd (i:=n+1) (x,y) ↔ ∃ z, X.d n z = x ∧ Y.bd (f.app n z - y) := by
  cases n with
  | zero =>
    exact ⟨fun ⟨z,h⟩ => ⟨z,congrArg Prod.fst h,sub_eq_zero.mpr (congrArg Prod.snd h)⟩,
      fun ⟨z,h,e⟩ => ⟨z,Prod.ext h (sub_eq_zero.mp e)⟩⟩
  | succ n =>
    constructor
    · rintro ⟨⟨z,w⟩,h⟩
      exact ⟨z,congrArg Prod.fst h,w,by
        have e : f.app _ z - Y.d _ w = y := congrArg Prod.snd h
        rw [← e,sub_sub_cancel]⟩
    · rintro ⟨z,h,w,e⟩
      exact ⟨(z,w),Prod.ext h (by change f.app _ z - Y.d _ w = y; rw [e,sub_sub_cancel])⟩

theorem cone_exact : (∀ n, f.cone.Exact n) ↔ f.Quasi := by
  constructor
  · intro h
    constructor
    · intro n x dx b
      cases n with
      | zero => exact h 0 x ((f.cone_zero x).mpr ⟨dx,b⟩)
      | succ n =>
        obtain ⟨y,e⟩ := b
        obtain ⟨z,hz,_⟩ := (f.cone_bd x y).mp
          (h _ _ ((f.cone_cycle x y).mpr ⟨dx,e.symm⟩))
        exact ⟨z,hz⟩
    · intro n y dy
      exact (f.cone_bd 0 y).mp (h _ _ ((f.cone_cycle 0 y).mpr
        ⟨map_zero _,(map_zero _).trans dy.symm⟩))
  · intro q n x hx
    cases n with
    | zero =>
      obtain ⟨dx,e⟩ := (f.cone_zero x).mp hx
      exact q.inj 0 x dx e
    | succ n =>
      change X.obj (n+1) × Y.obj n at x
      obtain ⟨x,y⟩ := x
      obtain ⟨dx,e⟩ := (f.cone_cycle x y).mp hx
      obtain ⟨z,rfl⟩ := q.inj (n+1) x dx ⟨y,e.symm⟩
      rw [f.comm] at e
      obtain ⟨w,dw,b⟩ := q.sur n (y-f.app n z) (by rw [map_sub,e,sub_self])
      refine (f.cone_bd _ _).mpr ⟨w+z,by rw [map_add,dw,zero_add],?_⟩
      rw [map_add,add_sub_assoc,← neg_sub,← sub_eq_add_neg]
      exact b

end Map
end Cx
end Monodromy.PL.Bar
