module

public import ArbitraryMonodromy.DescendSubdivisionNatural
public import ArbitraryMonodromy.SingularSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

/-! Affine realization of vertex lists in a topological standard simplex. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {n m l : ℕ}

def combine (v : Vert (Delta m) n) (p : Delta n) : Delta m where
  weights := ∑ i, p.weights i • (v i).weights
  nonneg j := by
    rw [_root_.sum_apply]
    apply sum_nonneg
    intro i _
    rw [_root_.smul_apply,smul_eq_mul]
    exact mul_nonneg (p.nonneg i) ((v i).nonneg j)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← mul_sum,StdSimplex.total_of_fintype,mul_one]

lemma weights_combine (v : Vert (Delta m) n) (p : Delta n) (j : Fin (m+1)) :
    (combine v p).weights j = ∑ i, p.weights i * (v i).weights j := by
  simp only [combine,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

def affine (v : Vert (Delta m) n) : C(Delta n,Delta m) where
  toFun := combine v
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    refine continuous_pi fun j => ?_
    simp only [Function.comp_apply,weights_combine]
    fun_prop

lemma weights_affine (v : Vert (Delta m) n) (p : Delta n) (j : Fin (m+1)) :
    (affine v p).weights j = ∑ i, p.weights i * (v i).weights j :=
  weights_combine v p j

def vertices (n : ℕ) : Vert (Delta n) n := StdSimplex.single

lemma affine_vertices (f : Fin (n+1) →o Fin (m+1)) :
    affine (vertices m ∘ f) = onDelta f := by
  apply ContinuousMap.ext
  intro p
  apply StdSimplex.ext
  change (∑ i, p.weights i • (StdSimplex.single (R := ℝ) (f i)).weights) =
    (StdSimplex.map f p).weights
  rw [StdSimplex.weights_map,Finsupp.mapDomain,Finsupp.sum_fintype _ _ (by simp)]
  simp [Finsupp.smul_single]

lemma affine_id (n : ℕ) : affine (vertices n) = ContinuousMap.id _ :=
  (affine_vertices (OrderHom.id (α := Fin (n+1)))).trans (onDelta_id n)

lemma affine_single (v : Vert (Delta m) n) (i : Fin (n+1)) :
    affine v (vertices n i) = v i := by
  apply StdSimplex.ext
  ext j
  simp [weights_affine,vertices,Finsupp.single_apply]

lemma affine_comp (v : Vert (Delta m) n) (w : Vert (Delta n) l) :
    affine (affine v ∘ w) = (affine v).comp (affine w) := by
  apply ContinuousMap.ext
  intro p
  apply StdSimplex.ext
  ext j
  simp only [weights_affine,Function.comp_apply,ContinuousMap.comp_apply,mul_sum,
    sum_mul,mul_assoc]
  rw [sum_comm]

def centre (n : ℕ) : Delta n where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => ((n:ℝ)+1)⁻¹)
  nonneg i := by change 0 ≤ ((n:ℝ)+1)⁻¹; positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [mul_inv_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)]

def bar (m : ℕ) : Centre (Delta m) := fun n v => affine v (centre n)

lemma affine_preserves (v : Vert (Delta m) n) : Preserves (bar n) (bar m) (affine v) :=
  fun l w => DFunLike.congr_fun (affine_comp v w) (centre l)

lemma bar_weight (v : Vert (Delta m) n) (j : Fin (m+1)) :
    (bar m n v).weights j = ((n:ℝ)+1)⁻¹ * ∑ i, (v i).weights j := by
  unfold bar
  rw [weights_affine,mul_sum]
  rfl

end Monodromy.Singular.Subdivision
