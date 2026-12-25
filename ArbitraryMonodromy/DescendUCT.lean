module

public import ArbitraryMonodromy.DescendProductCoefficients

@[expose] public section

/-! Universal coefficients over a field. Finite-dimensional scalar
cohomology in the specified degree suffices. -/

noncomputable section
namespace Monodromy.Singular.UCT
open LocalSystems CategoryTheory TensorProduct
universe u v w
variable {k : Type u} [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ)
    {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]


variable {I : Type*} (b : Module.Basis I k (H k X n))

def extract (V : Type u) [AddCommGroup V] [Module k V] (j : I) :
    V ⊗[k] H k X n →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (TensorProduct.map LinearMap.id (b.coord j))

lemma extract_tmul (j : I) (v : V) (x : H k X n) :
    extract X n b V j (v ⊗ₜ[k] x) = b.repr x j • v := rfl

lemma reconstruct [Fintype I] (x : V ⊗[k] H k X n) :
    (∑ j, extract X n b V j x ⊗ₜ[k] b j) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul v x =>
    simp only [extract_tmul,smul_tmul,← tmul_sum,b.sum_repr]
  | add x y hx hy =>
    simp only [map_add,add_tmul,Finset.sum_add_distrib,hx,hy]

lemma extract_coordinate (f : V →ₗ[k] k) (j : I) (x : V ⊗[k] H k X n) :
    f (extract X n b V j x) = b.coord j (hom X n f (extend X n V x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul v x =>
    rw [extract_tmul,coordinate,map_smul,map_smul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add,hx,hy]

theorem injective (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k (H k X n)] :
    Function.Injective (extend (k := k) X n V) := by
  let b := Module.finBasis k (H k X n)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he (j) : extract X n b V j x = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro f
    rw [extract_coordinate,hx,map_zero,map_zero]
  exact (reconstruct X n b x).symm.trans (by simp only [he,zero_tmul,Finset.sum_const_zero])

/-- The canonical extension of coefficients is an isomorphism whenever
the scalar cohomology group is finite-dimensional. -/
def equiv (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k (H k X n)] :
    V ⊗[k] H k X n ≃ₗ[k] Ordinary (ModuleCat.of k V) X n :=
  LinearEquiv.ofBijective _ ⟨injective X n V,surjective X n V⟩

lemma equiv_apply [FiniteDimensional k (H k X n)] (x : V ⊗[k] H k X n) :
    equiv X n V x = extend X n V x := rfl

end Monodromy.Singular.UCT
