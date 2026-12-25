module

public import ArbitraryMonodromy.RationalSphereMap

@[expose] public section

/-! Comparing two extensions with the same restriction below the chosen degree. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder DGA.Minimal
variable {A C : DGA ℚ} {n : ℕ} (hc : C.unit ≠ 0) (ha : Low A n)
    (f g : (limit C).Hom A)
    (same : ∀ i x, f.map i ((inclusion C n).map i x) = g.map i ((inclusion C n).map i x))

include same in
lemma invariant_difference (v : (generators C n).V) (z : A.Z (n+2))
    (hz : z.val = f.map _ (generator C n v) - g.map _ (generator C n v)) :
    hopf hc ha f (indecomposables C n v) - hopf hc ha g (indecomposables C n v) =
      A.toH _ z := by
  let w := witness hc ha f
  let u : Witness g n := ⟨w.L,fun i x => (w.commute i x).trans (same i x)⟩
  have he : w.normal v - u.normal v = z := by
    apply Subtype.ext
    rw [Submodule.coe_sub,hz,w.normal_val,u.normal_val]
    have hu : u.fixup v = w.fixup v := rfl
    rw [hu]
    abel
  rw [hopf,hopf,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply,Witness.independent (witness hc ha g) hc ha u]
  exact (map_sub (A.toH (n+2)) (w.normal v) (u.normal v)).symm.trans (congrArg _ he)

include same in
lemma invariant_same
    (gen : ∀ v, f.map _ (generator C n v) = g.map _ (generator C n v)) :
    hopf hc ha f = hopf hc ha g := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (indecomposables C n).surjective x
  rw [←sub_eq_zero,invariant_difference hc ha f g same v 0 (by rw [gen,sub_self];rfl),map_zero]

include same in
lemma invariant_exact (he : hopf hc ha f = hopf hc ha g) (v : (generators C n).V) :
    ∃ c, A.d (n+1) c = f.map _ (generator C n v) - g.map _ (generator C n v) := by
  let z : A.Z (n+2) := ⟨_,show A.d (n+2)
      (f.map _ (generator C n v) - g.map _ (generator C n v)) = 0 by
    rw [map_sub,←f.map_d,←g.map_d,generator_d,same,sub_self]⟩
  apply (A.zero_iff z).mp
  rw [←invariant_difference hc ha f g same v z rfl,he,sub_self]

end Monodromy.PL.DGA.Pairing

