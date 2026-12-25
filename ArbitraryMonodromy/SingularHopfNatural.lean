module

public import ArbitraryMonodromy.SingularHopfGenerator

@[expose] public section

/-! Naturality and independence of the lift follow by lifting once
more into the cone on the double cone pullback. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder DGA.Minimal

variable {A B C : DGA ℚ} {n i : ℕ}

lemma primitive_above (hc : C.unit ≠ 0)
    (h : ∀ i, 2 ≤ i → i ≤ n+1 → Subsingleton (A.H i))
    (p : (model C n).Hom A) (z : (model C n).obj (i+1))
    (hz : (model C n).d _ z = 0) : ∃ w, A.d i w = p.map _ z := by
  obtain ⟨L,hL⟩ := lift_lower C A hc n h p
  have he : (cone A).A.d _ (L.map _ z) = 0 := by rw [←L.map_d,hz,map_zero]
  refine ⟨(res A).map _ (primitive A i (L.map _ z)),?_⟩
  rw [← (res A).map_d,primitive_d _ _ he]
  exact hL _ _

namespace Witness
variable {f : (limit C).Hom A} {g : (limit C).Hom B} (w : Witness f n)
    (u : Witness g n) (r : A.Hom B)

lemma natural (hc : C.unit ≠ 0) (hb : Low B n)
    (e : ∀ i x, r.map i (f.map i x) = g.map i x) (v : (generators C n).V) :
    r.mapH (n+2) (w.invariant v) = u.invariant v := by
  obtain ⟨t,ht⟩ := primitive_above hc (double_low r hb)
    (both w u r e) _ ((generators C n).closed v)
  have hl : (cone A).A.d _ ((left r).map _ t) = w.L.map _ ((generators C n).δ v) := by
    rw [← (left r).map_d,ht]
    rfl
  have hr : (cone B).A.d _ ((right r).map _ t) = u.L.map _ ((generators C n).δ v) := by
    rw [← (right r).map_d,ht]
    rfl
  let z : A.Z (n+2) :=
    ⟨f.map _ (generator C n v) - (res A).map _ ((left r).map _ t),by
      change A.d _ (_ - _) = 0
      rw [map_sub,← f.map_d,generator_d,← (res A).map_d,hl,w.commute,sub_self]⟩
  rw [w.evaluate v _ hl z rfl,Hom.mapH_toH]
  symm
  apply u.evaluate v _ hr
  change r.map _ (_ - _) = _
  rw [map_sub,e,square]

lemma independent (hc : C.unit ≠ 0) (ha : Low A n) (w' : Witness f n)
    (v : (generators C n).V) : w.invariant v = w'.invariant v := by
  have h := natural w w' (Hom.id A) hc ha (by intros;rfl) v
  rwa [Hom.mapH_id,LinearMap.id_apply] at h

lemma closed (v : (generators C n).V) (hv : (generators C n).δ v = 0)
    (z : A.Z (n+2)) (hz : z.val = f.map _ (generator C n v)) :
    w.invariant v = A.toH (n+2) z := by
  exact w.evaluate v 0 (by rw [hv,map_zero,map_zero]) z (by rw [map_zero,sub_zero,hz])

end Witness

def hopf (hc : C.unit ≠ 0) (ha : Low A n) (f : (limit C).Hom A) :
    (limit C).Q (n+2) →ₗ[ℚ] A.H (n+2) :=
  (witness hc ha f).invariant.comp (indecomposables C n).symm.toLinearMap

lemma hopf_natural (hc : C.unit ≠ 0) (ha : Low A n) (hb : Low B n)
    (f : (limit C).Hom A) (g : (limit C).Hom B)
    (r : A.Hom B) (e : ∀ i x, r.map i (f.map i x) = g.map i x)
    (v : (limit C).Q (n+2)) :
    r.mapH _ (hopf hc ha f v) = hopf hc hb g v :=
  Witness.natural _ _ r hc hb e ((indecomposables C n).symm v)

end Monodromy.PL.DGA.Pairing
