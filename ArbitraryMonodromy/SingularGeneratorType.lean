module

public import ArbitraryMonodromy.SingularGeneratorIndex

@[expose] public section

/-! A simply connected minimal differential graded algebra is of
finite type if its cohomology is of finite type. In degree n the
differential lands in products of strictly lower degrees, since
there are no degree-one factors. -/

noncomputable section
namespace Monodromy.PL.DGA
open scoped TensorProduct
variable {k : Type} [Field k] {A : DGA k} {n i : ℕ}

private lemma finite_extension {M N : Type} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (f : M →ₗ[k] N)
    (hk : FiniteDimensional k (LinearMap.ker f)) (hr : FiniteDimensional k (LinearMap.range f)) :
    FiniteDimensional k M := by
  obtain ⟨p,hp⟩ := (LinearMap.ker f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  apply FiniteDimensional.of_injective (p.prod f.rangeRestrict)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have he : f x = 0 := congrArg Subtype.val (congrArg Prod.snd hx)
  let y : LinearMap.ker f := ⟨x,he⟩
  have hy : y = 0 := (DFunLike.congr_fun hp y).symm.trans (congrArg Prod.fst hx)
  exact congrArg Subtype.val hy

lemma finite_products (hm : A.MinimalDifferential)
    (fin : ∀ i < n, FiniteDimensional k (A.obj i)) :
    FiniteDimensional k (A.decomposable (n+1)) := by
  let J := {p : Fin n × Fin n // p.1.val + p.2.val = n+1}
  let U : J → Submodule k (A.obj (n+1)) := fun p =>
    LinearMap.range (TensorProduct.lift (A.mul _ _ _ p.property))
  have hu (p : J) : FiniteDimensional k (U p) := by
    have := fin _ p.val.1.isLt
    have := fin _ p.val.2.isLt
    exact LinearMap.finiteDimensional_range _
  have := Submodule.finiteDimensional_iSup U
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ p, U p)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  by_cases he : i = 1
  · subst i
    rw [hm.degree_one.elim x 0,LinearMap.map_zero₂]
    exact Submodule.zero_mem _
  by_cases he' : j = 1
  · subst j
    rw [hm.degree_one.elim y 0,map_zero]
    exact Submodule.zero_mem _
  let p : J := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),e⟩
  exact (le_iSup U p) (show A.mul i j (n+1) e x y ∈ U p from
    ⟨x ⊗ₜ[k] y,TensorProduct.lift.tmul x y⟩)

theorem finite_obj (hr : A.Reduced) (hm : A.MinimalDifferential)
    (finite : ∀ i, FiniteDimensional k (A.H i)) (n : ℕ) :
    FiniteDimensional k (A.obj n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      apply FiniteDimensional.of_surjective (LinearMap.toSpanSingleton k _ A.unit)
      intro x
      obtain ⟨c,hc⟩ := hr.degreeZero x
      exact ⟨c,hc.symm⟩
    | succ n =>
      have fprev := ih n (by omega)
      have fprod := finite_products hm ih
      have fker : FiniteDimensional k (A.Z (n+1)) := by
        apply finite_extension (A.toH (n+1))
        · rw [A.kernel,boundaries]
          exact LinearMap.finiteDimensional_range _
        have := finite (n+1)
        infer_instance
      apply finite_extension (A.d (n+1)) fker
      apply Submodule.finiteDimensional_of_le (S₂ := A.decomposable (n+1+1))
      rintro _ ⟨x,rfl⟩
      exact hm.decomposes _ (by omega) x

theorem finite_Q (hr : A.Reduced) (hm : A.MinimalDifferential)
    (finite : ∀ i, FiniteDimensional k (A.H i)) (n : ℕ) :
    FiniteDimensional k (A.Q n) := by
  have := finite_obj hr hm finite n
  exact Module.Finite.quotient _ _

namespace Minimal
variable (B : DGA k)

theorem finite_indecomposables (hc : B.SimplyConnected)
    (finite : ∀ i, FiniteDimensional k (B.H i)) (n : ℕ) :
    FiniteDimensional k ((limit B).Q n) := by
  apply finite_Q (limit_reduced B) (limit_minimal B) _ n
  intro i
  have := finite i
  exact FiniteDimensional.of_injective _ ((projection B).equiv (quasiIso B hc) i).injective

theorem finite_index_of_stops (hc : B.SimplyConnected)
    (finite : ∀ i, FiniteDimensional k (B.H i)) (bound : Stops B n) :
    Finite (Index B) := finite_index B bound fun _ => finite_indecomposables B hc finite _

end Minimal
end Monodromy.PL.DGA

namespace Monodromy.PL
open DGA
variable (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ}

theorem finite_minimal_Q (finite : ∀ i, FiniteDimensional ℚ (Singular.H ℚ X i)) (n : ℕ) :
    FiniteDimensional ℚ ((minimalForms X).Q n) := by
  apply finite_Q (Minimal.limit_reduced _) (Minimal.limit_minimal _) _ n
  intro i
  have := finite i
  exact FiniteDimensional.of_injective _ (minimalH X i).injective

theorem finite_minimal_index (finite : ∀ i, FiniteDimensional ℚ (Singular.H ℚ X i))
    (bound : Minimal.Stops (rationalForms X) n) :
    Finite (Minimal.Index (rationalForms X)) :=
  Minimal.finite_index _ bound fun _ => finite_minimal_Q X finite _

end Monodromy.PL
