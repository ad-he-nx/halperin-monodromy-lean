module

public import ArbitraryMonodromy.ScalarRestriction
public import ArbitraryMonodromy.SingularTorus
public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! Lifting simplices through the universal covering of the circle. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u
namespace Circle
open MappingTorus Scalar
variable {k : Type u} [Field k]

def p : C(ℝ, Base) := ⟨_,AddCircle.continuous_mk' _⟩

lemma onto : Function.Surjective p := QuotientAddGroup.mk'_surjective _

theorem connected : PathConnectedSpace Base := onto.pathConnectedSpace p.continuous

def twice : C(Base,Base) := ⟨fun x => x+x,by fun_prop⟩
def dbl : C(ℝ,ℝ) := ⟨fun x => x+x,by fun_prop⟩
def tr (r : ℝ) : C(ℝ,ℝ) := ⟨fun x => x+r,by fun_prop⟩

lemma twice_p : twice.comp p = p.comp dbl :=
  ContinuousMap.ext fun _ => (AddCircle.coe_add _ _ _).symm

lemma p_tr {r : ℝ} (hr : p r = 0) : p.comp (tr r) = p := by
  ext x
  exact (AddCircle.coe_add _ _ _).trans ((congrArg (p x + ·) hr).trans (add_zero _))

lemma lift_simplex {n : ℕ} (σ : Simplex Base n) : ∃ a : Simplex ℝ n, p.comp a = σ := by
  obtain ⟨b,hb⟩ := onto (σ (first n))
  let G := σ.comp (contraction n).symm.toContinuousMap
  let c : Simplex ℝ n := .const _ b
  have hc (x) : G (0,x) = (c x:Base) :=
    (congrArg σ ((contraction n).symm.map_zero_left x)).trans hb.symm
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let r := cov.liftHomotopy G c hc
  refine ⟨⟨fun x => r (1,x), by fun_prop⟩,ContinuousMap.ext fun x => ?_⟩
  exact (congrFun (cov.liftHomotopy_lifts G c hc) (1,x)).trans
    (congrArg σ ((contraction n).symm.map_one_left x))

lemma res_inj (n : ℕ) : Function.Injective (res (k := k) (n := n) p) := by
  intro u v e
  funext σ
  obtain ⟨a,rfl⟩ := lift_simplex σ
  exact congrFun e a

lemma zero_constant (z : co k ℝ 0) (hz : d z = 0) (a b : Simplex ℝ 0) :
    z a = z b := by
  let F : (ContinuousMap.id ℝ).Homotopy (ContinuousMap.const _ 0) := {
    toFun t := (1-(t.1:ℝ))*t.2
    map_zero_left _ := by simp
    map_one_left _ := by simp
  }
  have eq (s : Simplex ℝ 0) : z (ContinuousMap.const _ 0) = z s := by
    have H := Prism.zero F (V := ModuleCat.of k k) z s
    change ordinaryD (ModuleCat.of k k) ℝ 0 z = 0 at hz
    rw [hz,map_zero] at H
    exact sub_eq_zero.mp H.symm
  exact (eq a).symm.trans (eq b)

end Circle

end Monodromy.Singular
