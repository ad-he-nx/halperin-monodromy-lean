module

public import ArbitraryMonodromy.SingularHopfPair
public import ArbitraryMonodromy.RationalLower

@[expose] public section

/-! A rational Hopf invariant for each generator of the minimal
algebra. A lift of the previous stage to the polynomial cone turns
the differential of that generator into a specified boundary. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder DGA.Minimal

variable {A B C : DGA ℚ} {n i : ℕ}

def Low (A : DGA ℚ) (n : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n+1 → Subsingleton (A.H i)

structure Witness (f : (limit C).Hom A) (n : ℕ) where
  L : (model C n).Hom (cone A).A
  commute : ∀ i x, (res A).map i (L.map i x) = f.map i ((inclusion C n).map i x)

def witness (hc : C.unit ≠ 0) (ha : Low A n) (f : (limit C).Hom A) :
    Witness f n :=
  let t := lift_lower C A hc n (fun i hi => ha i (by omega)) (f.comp (inclusion C n))
  ⟨t.choose,t.choose_spec⟩

namespace Witness

variable {f : (limit C).Hom A} (w : Witness f n)

def fixup : (generators C n).V →ₗ[ℚ] (cone A).A.obj (n+2) :=
  (primitive A (n+2)).comp ((w.L.map (n+3)).comp (generators C n).δ)

lemma fixup_d (v : (generators C n).V) :
    (cone A).A.d _ (w.fixup v) = w.L.map _ ((generators C n).δ v) :=
  primitive_d A _ (by rw [LinearMap.comp_apply,←w.L.map_d,Generators.closed,map_zero])

def normal : (generators C n).V →ₗ[ℚ] A.Z (n+2) :=
  (((f.map _).comp (generator C n)) -
    ((res A).map _).comp w.fixup).codRestrict _ (by
      intro v
      change A.d _ (f.map _ (generator C n v) - (res A).map _ (w.fixup v)) = 0
      rw [map_sub,← f.map_d,generator_d,← (res A).map_d,w.fixup_d,w.commute,sub_self])

lemma normal_val (v : (generators C n).V) :
    (w.normal v).val = f.map _ (generator C n v) - (res A).map _ (w.fixup v) := rfl

def invariant : (generators C n).V →ₗ[ℚ] A.H (n+2) :=
  (A.toH (n+2)).comp w.normal

lemma evaluate (v : (generators C n).V) (a : (cone A).A.obj (n+2))
    (ha : (cone A).A.d _ a = w.L.map _ ((generators C n).δ v))
    (z : A.Z (n+2)) (hz : z.val = f.map _ (generator C n v) - (res A).map _ a) :
    w.invariant v = A.toH (n+2) z := by
  have hc : (cone A).A.d _ (a - w.fixup v) = 0 := by
    rw [map_sub,ha,w.fixup_d,sub_self]
  change A.toH _ (w.normal v) = _
  rw [←sub_eq_zero,←map_sub,A.zero_iff]
  refine ⟨(res A).map _ (primitive A _ (a - w.fixup v)),?_⟩
  rw [← (res A).map_d,primitive_d _ _ hc,map_sub,Submodule.coe_sub,w.normal_val,hz]
  abel

variable {g : (limit C).Hom B} (u : Witness g n)
    (r : A.Hom B) (e : ∀ i x, r.map i (f.map i x) = g.map i x)

def both (e : ∀ i x, r.map i (f.map i x) = g.map i x) :
    (model C n).Hom (double r) where
  map i := {
    toFun x := Pullback.pair (r.comp (res A)) (res B) (w.L.map i x) (u.L.map i x)
      (by change r.map _ ((res A).map _ _) = _; rw [w.commute,e,u.commute])
    map_add' x y := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
    map_smul' c x := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))
  }
  map_d i x := Subtype.ext (Prod.ext (w.L.map_d _ _) (u.L.map_d _ _))
  map_mul _ _ _ _ _ _ := Subtype.ext (Prod.ext (w.L.map_mul _ _ _ _ _ _) (u.L.map_mul _ _ _ _ _ _))
  map_unit := Subtype.ext (Prod.ext w.L.map_unit u.L.map_unit)

end Witness
end Monodromy.PL.DGA.Pairing
