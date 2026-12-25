module

public import ArbitraryMonodromy.CircleLift

@[expose] public section

/-! Translation of primitives on the universal cover computes the doubling map. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u
namespace Circle
open MappingTorus Scalar
variable {k : Type u} [Field k]

lemma discrepancy {x : co k Base 1} {w : co k ℝ 0} (hw : d w = res p x)
    (r : ℝ) (hr : p r = 0) (a b : Simplex ℝ 0) :
    w ((tr r).comp a) - w a = w ((tr r).comp b) - w b :=
  zero_constant (res (tr r) w - w)
    (by rw [map_sub,d_res,hw,res_comp,p_tr hr,sub_self]) a b

def pt (r : ℝ) : Simplex ℝ 0 := .const _ r

lemma descends {x : co k Base 1} {w : co k ℝ 0} (hw : d w = res p x)
    (a b : Simplex ℝ 0) (hab : p.comp a = p.comp b) :
    w (dbl.comp a) - (w a + w a) = w (dbl.comp b) - (w b + w b) := by
  have reduced (s : Simplex ℝ 0) : ∃ t, s = pt t := by
    refine ⟨s (first 0),ContinuousMap.ext fun u => congrArg s ?_⟩
    exact (inferInstance : Subsingleton (Convexity.StdSimplex ℝ (Fin 1))).elim _ _
  obtain ⟨s,rfl⟩ := reduced a
  obtain ⟨t,rfl⟩ := reduced b
  let r := t-s
  have h : p (s+r) = p t := by rw [show s+r = t by unfold r; ring]
  have e : p s = p t := DFunLike.congr_fun hab (first 0)
  have hr : p r = 0 := add_left_cancel (a := p s) (by
    rw [add_zero]
    exact (AddCircle.coe_add _ _ _).symm.trans (h.trans e.symm))
  have h₁ := discrepancy hw r hr (pt (s+s)) (pt s)
  have h₂ := discrepancy hw r hr (pt (s+t)) (pt s)
  have ht (u) : (tr r).comp (pt u) = pt (u+r) := rfl
  rw [ht,ht,show s+s+r = s+t by unfold r; ring,show s+r=t by unfold r; ring] at h₁
  rw [ht,ht,show s+t+r = t+t by unfold r; ring,show s+r=t by unfold r; ring] at h₂
  change w (pt (s+s)) - (w (pt s) + w (pt s)) = w (pt (t+t)) - (w (pt t) + w (pt t))
  rw [sub_eq_iff_eq_add.mp h₂,sub_eq_iff_eq_add.mp h₁]
  abel

lemma descend {x : co k Base 1} {w : co k ℝ 0} (hw : d w = res p x) :
    ∃ z, d z = res twice x - (x + x) := by
  choose a ha using (lift_simplex (n := 0))
  let z : co k Base 0 := fun s => w (dbl.comp (a s)) - (w (a s) + w (a s))
  have hz : res p z = res dbl w - (w+w) :=
    funext fun s => descends hw _ _ (ha (p.comp s))
  refine ⟨z,res_inj _ ?_⟩
  rw [← d_res,hz,map_sub,d_res,map_add,hw,res_comp,map_sub,map_add,res_comp,twice_p]

/-- Pullback under doubling on the circle multiplies H¹ by two. -/
theorem twice_action (x : H k Base 1) : mapH k twice 1 x = x + x := by
  obtain ⟨z,rfl⟩ := (D k Base).onto 1 (L k Base) x
  have : ContractibleSpace ℝ := (contractible_iff_id_nullhomotopic _).mpr ⟨0,⟨{
    toFun t := (1-(t.1:ℝ))*t.2
    map_zero_left _ := by simp
    map_one_left _ := by simp
  }⟩⟩
  have hz : cls (Scalar.pull p z) = 0 := Fib.Contractible.positive _
  obtain ⟨w,hw⟩ := (zero_iff _).mp hz
  change d w = res p (show co k Base 1 from z.val) at hw
  change cls (Scalar.pull twice z) = cls z + cls z
  rw [← map_add,← sub_eq_zero,← map_sub,zero_iff]
  exact descend hw

end Circle

end Monodromy.Singular
