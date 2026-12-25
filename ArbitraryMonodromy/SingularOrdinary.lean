module

public import ArbitraryMonodromy.SingularPrism
public import ArbitraryMonodromy.SingularPrismSum

@[expose] public section

/-! The ordinary coefficient case of singular pullback. The prism gives
an explicit cochain homotopy including the degree-zero endpoint. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    {V : ModuleCat.{u} k} {n : ℕ}

abbrev constant (X : Type v) [TopologicalSpace X] (V : ModuleCat.{u} k) :
    System k X := (CategoryTheory.Functor.const _).obj V

def ordinaryD (V : ModuleCat.{u} k) (X : Type v) [TopologicalSpace X] (n : ℕ) :
    (Simplex X n → V) →ₗ[k] (Simplex X (n+1) → V) :=
  (D k X).d n (constant X V)

lemma ordinaryD_apply (x : Simplex X n → V) (σ : Simplex X (n+1)) :
    ordinaryD V X n x σ = ∑ i ∈ Finset.range (n+2), (-1:k)^i •
      x (σ.comp (onDelta (SimplexData.omitAt n i))) := by
  let ev : (C (n+1)).obj (constant X V) →ₗ[k] V := LinearMap.proj σ
  have e := congrArg ev (d_sum (L := constant X V) (n := n) x)
  rw [map_sum] at e
  refine e.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

namespace Prism
open SimplexData Finset
variable {f g : ContinuousMap X Y} (H : f.Homotopy g)

def K (V : ModuleCat.{u} k) (n : ℕ) :
    (Simplex Y (n+1) → V) →ₗ[k] (Simplex X n → V) where
  toFun x σ := ∑ i ∈ range (n+1), (-1:k)^i • x (prism H σ i)
  map_add' x y := by
    funext σ
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c x := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma K_apply (x : Simplex Y (n+1) → V) (σ : Simplex X n) :
    K H V n x σ = ∑ i ∈ range (n+1), (-1:k)^i • x (prism H σ i) := rfl

lemma zero (x : Simplex Y 0 → V) (σ : Simplex X 0) :
    K H V 0 (ordinaryD V Y 0 x) σ = x (g.comp σ) - x (f.comp σ) := by
  simp only [K_apply,ordinaryD_apply,Finset.sum_range_succ,Finset.range_zero,sum_empty,
    zero_add,pow_zero,pow_one,one_smul,neg_one_smul,← sub_eq_add_neg]
  rw [start H (n := 0),stop H (n := 0)]

theorem homotopy (x : Simplex Y (n+1) → V) (σ : Simplex X (n+1)) :
    K H V (n+1) (ordinaryD V Y (n+1) x) σ + ordinaryD V X n (K H V n x) σ =
      x (g.comp σ) - x (f.comp σ) := by
  let a := fun i j => x ((prism H σ i).comp (onDelta (omitAt (n+1) j)))
  let b := fun i j => x (prism H (σ.comp (onDelta (omitAt n j))) i)
  have he := cancel k (n := n+1) a b (by
    intro i hi j hj
    exact congrArg x (left H σ (by omega) hj)) (by
    intro i hi j hj
    exact congrArg x (right H σ (by omega) hj)) (by
    intro i hi
    exact congrArg x (middle H σ hi))
  simp only [a,b,start,stop] at he
  simp only [K_apply,ordinaryD_apply,smul_sum,smul_smul,← pow_add]
  rw [sum_comm (s := range (n+2)) (t := range (n+1))]
  refine Eq.trans ?_ he
  apply congrArg₂ (·+·) rfl
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.add_comm j i]

end Prism
end Monodromy.Singular
