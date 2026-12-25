module

public import ArbitraryMonodromy.DescendTotalRing

@[expose] public section

/-! A model of the fibre cohomology algebra is equivalently an algebra
isomorphism from ordinary cohomology with its intrinsic cup product.
Under this equivalence the grading is the image of the summands. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {Y : Type w} [TopologicalSpace Y] {i j l n : ℕ}


namespace Model
variable {A : Type u} [CommRing A] [Algebra k A] (M : Model k Y A)

lemma equiv_mul (x y : Total k Y) : M.equiv (x*y) = M.equiv x * M.equiv y := by
  let : Ring (Total k Y) := inferInstance
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add x z hx hz => rw [add_mul,map_add,hx,hz,map_add,add_mul]
  | of i x =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add y z hy hz => rw [mul_add,map_add,hy,hz,map_add,mul_add]
    | of j y =>
      change M.equiv (single i x * single j y) = M.equiv (single i x) * M.equiv (single j y)
      rw [single_mul,M.cup]

def algebraEquiv : Total k Y ≃ₐ[k] A := AlgEquiv.ofLinearEquiv M.equiv M.equiv_mul

def ofAlgebraEquiv (e : Total k Y ≃ₐ[k] A) : Model k Y A where
  equiv := e.toLinearEquiv
  cup x y := by
    rw [← single_mul]
    exact map_mul e _ _

def equivalence (k : Type u) [Field k] (Y : Type w) [TopologicalSpace Y]
    (A : Type u) [CommRing A] [Algebra k A] :
    Model k Y A ≃ (Total k Y ≃ₐ[k] A) where
  toFun := algebraEquiv
  invFun := ofAlgebraEquiv
  left_inv _ := rfl
  right_inv _ := rfl

lemma grade_ofAlgebraEquiv (e : Total k Y ≃ₐ[k] A) (n : ℕ) :
    (ofAlgebraEquiv e).grade n = (single n).range.map e.toLinearEquiv.toLinearMap := by
  change LinearMap.range (e.toLinearEquiv.toLinearMap.comp (single n)) = _
  rw [LinearMap.range_comp]

end Model

end Monodromy.Singular.Fib
