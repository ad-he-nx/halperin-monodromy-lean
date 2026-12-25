module

public import ArbitraryMonodromy.DescendUCTNatural

@[expose] public section

/-! Universal coefficients when the coefficient module has finite
dimension. No finiteness hypothesis on the base space is needed. -/

noncomputable section
namespace Monodromy.Singular.UCT
open TensorProduct
universe u v
variable {k : Type u} [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ)
    {V : Type u} [AddCommGroup V] [Module k V] {I : Type*} [Fintype I]

def resolve (b : Module.Basis I k V) :
    Ordinary (ModuleCat.of k V) X n →ₗ[k] V ⊗[k] H k X n :=
  ∑ i, (TensorProduct.mk k V (H k X n) (b i)).comp (hom X n (b.coord i))

lemma resolve_apply (b : Module.Basis I k V) (x : Ordinary (ModuleCat.of k V) X n) :
    resolve X n b x = ∑ i, b i ⊗ₜ[k] hom X n (b.coord i) x := by
  rw [resolve,LinearMap.sum_apply]
  rfl

lemma resolve_extend (b : Module.Basis I k V) (x : V ⊗[k] H k X n) :
    resolve X n b (extend X n V x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul v x =>
    rw [resolve_apply]
    simp only [coordinate,← smul_tmul,← sum_tmul]
    exact congrArg (· ⊗ₜ[k] x) (b.sum_repr v)
  | add x y hx hy => rw [map_add,map_add,hx,hy]

def applyCoeff (x : Ordinary (ModuleCat.of k V) X n) :
    (V →ₗ[k] V) →ₗ[k] Ordinary (ModuleCat.of k V) X n where
  toFun f := hom X n f x
  map_add' f g := by rw [hom_add];rfl
  map_smul' a f := by rw [hom_smul];rfl

lemma applyCoeff_sum (b : Module.Basis I k V) (x : Ordinary (ModuleCat.of k V) X n) :
    (∑ i, applyCoeff X n x ((times (b i)).comp (b.coord i))) = x := by
  have he : ∑ i, (times (b i)).comp (b.coord i) = (LinearMap.id : V →ₗ[k] V) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.sum_apply]
    exact b.sum_repr v
  rw [← map_sum,he]
  exact LinearMap.congr_fun (hom_id X n V) x

lemma extend_resolve (b : Module.Basis I k V) (x : Ordinary (ModuleCat.of k V) X n) :
    extend X n V (resolve X n b x) = x := by
  rw [resolve_apply,map_sum]
  refine Eq.trans ?_ (applyCoeff_sum X n b x)
  apply Finset.sum_congr rfl
  intro i _
  rw [extend_tmul]
  change _ = hom X n ((times (b i)).comp (b.coord i)) x
  rw [hom_comp,LinearMap.comp_apply]

def finiteEquiv (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    V ⊗[k] H k X n ≃ₗ[k] Ordinary (ModuleCat.of k V) X n :=
  LinearEquiv.ofLinearMap (extend X n V) (resolve X n (Module.finBasis k V))
    (LinearMap.ext (extend_resolve X n _)) (LinearMap.ext (resolve_extend X n _))

end Monodromy.Singular.UCT
