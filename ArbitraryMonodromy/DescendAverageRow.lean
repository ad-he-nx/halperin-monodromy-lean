module

public import ArbitraryMonodromy.DescendLoopTranslate
public import ArbitraryMonodromy.DescendPortionRead
public import ArbitraryMonodromy.DescendRange

@[expose] public section

/-! The invariant summand for left translations of paths. When left
and right translations of loops are homotopic, this summand has
constant coefficients on the base in every degree. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open BasedPath CategoryTheory Fib Fib.SerreLifting Scalar
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}

def Central (b : X) : Prop := ∀ p : O b, (pre p).Homotopic (post p)

variable [Fintype (FundamentalGroup X b)]

def projection (k : Type) [Field k] (b : X) [Fintype (FundamentalGroup X b)] :
    Filtered.Hom (T k (endpoint b)) (T k (endpoint b)) :=
  OverEnd.sum (fun g : FundamentalGroup X b => left (rep g))
    (Fintype.card (FundamentalGroup X b) : k)⁻¹

def onFibre (k : Type) [Field k] (b : X) [Fintype (FundamentalGroup X b)] (n : ℕ) :
    H k (fibre (endpoint b) b) n →ₗ[k] H k (fibre (endpoint b) b) n :=
  (Fintype.card (FundamentalGroup X b) : k)⁻¹ •
    ∑ g : FundamentalGroup X b, mapH k ((left (rep g)).vert b) n

lemma back_onFibre (z : H k (fibre (endpoint b) b) n) :
    back k b n (onFibre k b n z) = avg k b n (back k b n z) := by
  simp only [onFibre,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,avg_apply,left_op]
  rfl

variable (hc : Central b)

include hc in
lemma avg_move (g : FundamentalGroup X b) (z : H k (fibre (endpoint b) b) n) :
    avg k b n (back k b n (((disk b).serre.condition k).move g.asHom n z)) =
      avg k b n (back k b n z) := by
  let p := rep g
  have he : op k n g = mapH k (post p) n :=
    induce_homotopic (ModuleCat.of k k) (hc p) n
  rw [←avg_right g,he,←tag_rep g]
  exact congrArg (avg k b n) (post_transport p z)

variable [CharZero k] [PathConnectedSpace X] {V : ModuleCat k}

def portion (hc : Central b) (e : H k (K b) n ≃ₗ[k] V) :
    Portion (endpoint b) (constant X V) n (projection k b) := by
  let r := e.toLinearMap.comp ((mapH k (inc (K b)) n).comp
    ((avg k b n).comp (back k b n).toLinearMap))
  refine RelativeRead.portion (disk b).serre b r (projection k b) (onFibre k b n)
    (fun p x s => OverEnd.read_sum (disk b).serre (fun g : FundamentalGroup X b => left (rep g))
      b (Fintype.card (FundamentalGroup X b) : k)⁻¹ x s) ?_ ?_ ?_ ?_
  · intro y
    obtain ⟨z,hz⟩ := avg_onto (e.symm y)
    obtain ⟨w,rfl⟩ := (back k b n).surjective z
    exact ⟨w,(congrArg e hz).trans (e.apply_symm_apply y)⟩
  · intro x
    change e (mapH k (inc (K b)) n (avg k b n (back k b n x))) = 0 ↔ _
    rw [e.map_eq_zero_iff,avg_zero,←back_onFibre,(back _ _ _).map_eq_zero_iff]
  · intro x
    simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,back_onFibre]
    rw [avg_fix (fun g => avg_left g _)]
  · intro g x
    simp only [r,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,avg_move hc]

end Monodromy.Singular.LoopOps
