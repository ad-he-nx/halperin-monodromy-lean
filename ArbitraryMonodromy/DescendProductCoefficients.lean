module

public import ArbitraryMonodromy.DescendCoefficients

@[expose] public section

/-! Equality of classes with values in products of fields can be
checked one coordinate at a time. This permits an arbitrary vector
space as coefficient module even for spaces with infinitely many
singular simplices in each degree. -/

noncomputable section
namespace Monodromy.Singular.UCT
open LocalSystems CategoryTheory TensorProduct
universe u v w
variable {k : Type u} [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ)
    {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]


variable {I : Type u}

def projection (k : Type u) [Field k] (i : I) : (I → k) →ₗ[k] k :=
  LinearMap.proj i

theorem product_zero (x : Ordinary (ModuleCat.of k (I → k)) X n)
    (h : ∀ i, hom X n (projection k i) x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := (D k X).onto n (constant X (ModuleCat.of k (I → k))) x
  cases n with
  | zero =>
    have hz : z = 0 := by
      apply Subtype.ext
      funext σ i
      have hi : (D k X).cycleMap 0 (coeff X (projection k i)) z = 0 :=
        (D k X).zero_injective _ ((h i).trans (map_zero _).symm)
      exact congrFun (congrArg Subtype.val hi) σ
    rw [hz,map_zero]
  | succ n =>
    choose a ha using fun i => ((D k X).zero_iff
      ((D k X).cycleMap (n+1) (coeff X (projection k i)) z)).mp (h i)
    let y : Simplex X n → I → k := fun σ i => a i σ
    refine ((D k X).zero_iff z).mpr ⟨y,?_⟩
    funext σ i
    exact congrFun (((D k X).d_natural n (coeff X (projection k i)) y).symm.trans (ha i)) σ

theorem product_ext {x y : Ordinary (ModuleCat.of k (I → k)) X n}
    (h : ∀ i, hom X n (projection k i) x = hom X n (projection k i) y) : x = y := by
  apply sub_eq_zero.mp
  exact product_zero X n _ (fun i => by rw [map_sub,h,sub_self])

theorem product_surjective (I : Type u) [FiniteDimensional k (H k X n)] :
    Function.Surjective (extend (k := k) X n (I → k)) := by
  let b := Module.finBasis k (H k X n)
  intro x
  let c : I → H k X n := fun i => hom X n (projection k i) x
  refine ⟨∑ j, (fun i => b.repr (c i) j) ⊗ₜ[k] b j,?_⟩
  apply product_ext
  intro i
  rw [map_sum,map_sum]
  simp only [coordinate]
  exact b.sum_repr (c i)

/-- The evaluation map embeds a vector space into a product of fields.
The splitting need not be natural. -/
theorem retract (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] :
    ∃ (e : V →ₗ[k] (Module.Dual k V → k)) (r : (Module.Dual k V → k) →ₗ[k] V),
      r.comp e = LinearMap.id := by
  let e : V →ₗ[k] (Module.Dual k V → k) := LinearMap.pi id
  refine ⟨e,LinearMap.exists_leftInverse_of_injective e ?_⟩
  exact LinearMap.ker_eq_bot'.mpr (fun v hv =>
    (Module.forall_dual_apply_eq_zero_iff k v).mp (fun φ => congrFun hv φ))

theorem surjective (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k (H k X n)] :
    Function.Surjective (extend (k := k) X n V) := by
  obtain ⟨e,r,he⟩ := retract k V
  intro x
  obtain ⟨y,hy⟩ := product_surjective X n (Module.Dual k V) (hom X n e x)
  refine ⟨TensorProduct.map r LinearMap.id y,?_⟩
  rw [← natural,hy,← LinearMap.comp_apply,← hom_comp,he,hom_id,LinearMap.id_apply]

end Monodromy.Singular.UCT
