module

public import ArbitraryMonodromy.LocalCup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

@[expose] public section

/-!
The standard topological simplex and its induced maps on path classes.
Contractibility makes transport along the image of any two paths in a
simplex agree, including for simplices whose image has nontrivial loops.
-/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory Convexity
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))
abbrev Simplex (X : Type v) [TopologicalSpace X] (n : ℕ) := ContinuousMap (Delta n) X

variable {l m n : ℕ} {L M N : System k X}

def onDelta (f : Fin (m+1) →o Fin (n+1)) : ContinuousMap (Delta m) (Delta n) :=
  ⟨StdSimplex.map f, StdSimplex.continuous_map _ _⟩

lemma onDelta_id (n : ℕ) : onDelta (OrderHom.id (α := Fin (n+1))) = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => StdSimplex.map_id x

lemma onDelta_comp (g : Fin (m+1) →o Fin (n+1)) (f : Fin (l+1) →o Fin (m+1)) :
    onDelta (g.comp f) = (onDelta g).comp (onDelta f) :=
  ContinuousMap.ext fun x => StdSimplex.map_comp x f g


def first (n : ℕ) : Delta n := StdSimplex.single 0

def contraction (n : ℕ) : (ContinuousMap.id (Delta n)).Homotopy (ContinuousMap.const _ (first n)) where
  toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 (first n)
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    unfold Function.comp
    refine continuous_pi fun i => ?_
    simp only [unitInterval.coe_symm_eq, StdSimplex.weights_convexCombPair,
      add_apply,smul_apply,smul_eq_mul]
    fun_prop
  map_zero_left _ := by simp
  map_one_left _ := by simp

theorem contractible (n : ℕ) : ContractibleSpace (Delta n) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨contraction n⟩⟩

lemma uniquePath (p q : Delta n) :
    Subsingleton (FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk q) := by
  have := contractible n
  exact inferInstanceAs (Subsingleton (Path.Homotopic.Quotient p q))

def segment (p q : Delta n) : FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk q :=
  ⟦PathConnectedSpace.somePath p q⟧

def edge (σ : Simplex X n) (p q : Delta n) :
    FundamentalGroupoid.mk (σ p) ⟶ FundamentalGroupoid.mk (σ q) :=
  (FundamentalGroupoid.map σ).map (segment p q)

lemma edge_refl (σ : Simplex X n) (p : Delta n) : edge σ p p = 𝟙 _ := by
  have := uniquePath p p
  rw [edge, Subsingleton.elim (segment p p) (𝟙 _)]
  exact (FundamentalGroupoid.map σ).map_id _

lemma edge_trans (σ : Simplex X n) (p q r : Delta n) :
    edge σ p q ≫ edge σ q r = edge σ p r := by
  have := uniquePath p r
  have H := (FundamentalGroupoid.map σ).map_comp (segment p q) (segment q r)
  rw [Subsingleton.elim (segment p q ≫ segment q r) (segment p r)] at H
  exact H.symm

lemma edge_comp (σ : Simplex X n) (f : ContinuousMap (Delta m) (Delta n)) (p q : Delta m) :
    edge (σ.comp f) p q = edge σ (f p) (f q) := by
  have he : (FundamentalGroupoid.map f).map (segment p q) = segment (f p) (f q) :=
    (uniquePath (f p) (f q)).elim _ _
  have hom : edge (σ.comp f) p q =
      (FundamentalGroupoid.map σ).map ((FundamentalGroupoid.map f).map (segment p q)) := by
    change (Path.Homotopic.Quotient.map (segment p q) (σ.comp f)) = _
    rw [Path.Homotopic.Quotient.map_comp]
    rfl
  rw [hom,he]
  rfl

end Monodromy.Singular
