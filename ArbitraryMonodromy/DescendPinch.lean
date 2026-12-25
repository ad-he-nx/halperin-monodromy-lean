module

public import ArbitraryMonodromy.DescendCubeSphere
public import ArbitraryMonodromy.FilteredWedge
public import ArbitraryMonodromy.SingularHigherMap

@[expose] public section

/-! The pinch map representing cubical concatenation. Its composition
with either projection is homotopic to the identity of the sphere. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open scoped unitInterval Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def selfLoop (n : ℕ) : ↥(GenLoop (Fin (n+2)) (S n) (pt n)) :=
  ⟨quot n,quot_boundary n⟩

lemma sphereMap_self (n : ℕ) : sphereMap (selfLoop n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨u,rfl⟩ := quot_surjective n y
  exact sphereMap_apply (selfLoop n) u

def pinch (n : ℕ) : C(S n,W (pt n)) :=
  sphereMap (GenLoop.transAt 0 (Hurewicz.push (in₀ (pt n)) (selfLoop n))
    (Hurewicz.push (in₁ (pt n)) (selfLoop n)))

lemma pinch_comp (f : C(W (pt n),X)) {x : X} (p q : ↥(GenLoop (Fin (n+2)) X x))
    (h : f.comp (in₀ (pt n)) = sphereMap p) (e : f.comp (in₁ (pt n)) = sphereMap q) :
    f.comp (pinch n) = sphereMap (GenLoop.transAt 0 p q) := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨u,rfl⟩ := quot_surjective n y
  rw [ContinuousMap.comp_apply,pinch,sphereMap_apply,sphereMap_apply]
  have hp (v : Box n) : f (Hurewicz.push (in₀ (pt n)) (selfLoop n) v) = p v :=
    (DFunLike.congr_fun h (quot n v)).trans (sphereMap_apply p v)
  have hq (v : Box n) : f (Hurewicz.push (in₁ (pt n)) (selfLoop n) v) = q v :=
    (DFunLike.congr_fun e (quot n v)).trans (sphereMap_apply q v)
  simp only [GenLoop.transAt,GenLoop.coe_copy]
  split
  · exact hp _
  · exact hq _

def out₀ (n : ℕ) : C(W (pt n),S n) := ⟨fun z => z.val.1,by fun_prop⟩
def out₁ (n : ℕ) : C(W (pt n),S n) := ⟨fun z => z.val.2,by fun_prop⟩

lemma pinch_out₀ (n : ℕ) : ((out₀ n).comp (pinch n)).Homotopic (ContinuousMap.id _) := by
  rw [pinch_comp (out₀ n) (selfLoop n) GenLoop.const (sphereMap_self n).symm
    (sphereMap_const _ _).symm,←sphereMap_self n]
  apply sphereMap_homotopic
  exact Quotient.exact ((HomotopyGroup.mul_spec (i := 0) (p := GenLoop.const) (q := selfLoop n)).symm.trans
    (one_mul (M := π_ (n+2) (S n) (pt n)) ⟦selfLoop n⟧))

lemma pinch_out₁ (n : ℕ) : ((out₁ n).comp (pinch n)).Homotopic (ContinuousMap.id _) := by
  rw [pinch_comp (out₁ n) GenLoop.const (selfLoop n) (sphereMap_const _ _).symm
    (sphereMap_self n).symm,←sphereMap_self n]
  apply sphereMap_homotopic
  exact Quotient.exact ((HomotopyGroup.mul_spec (i := 0) (p := selfLoop n) (q := GenLoop.const)).symm.trans
    (mul_one (M := π_ (n+2) (S n) (pt n)) ⟦selfLoop n⟧))

end Monodromy.Singular.Sphere
