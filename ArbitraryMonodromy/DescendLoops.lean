module

public import ArbitraryMonodromy.DescendPath
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-! Detection by based loops and pointwise multiplication of maps
into a topological group in degree one. -/

noncomputable section
namespace Monodromy.Singular.Scalar
open LocalSystems.SimplexData Convexity
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {x y z : X}

def toPath (σ : Simplex X 1) : Path (σ (StdSimplex.single 0)) (σ (StdSimplex.single 1)) :=
  intervalPath.map σ.continuous

lemma path_simplex (σ : Simplex X 1) : asSimplex (toPath σ) = σ := by
  apply ContinuousMap.ext
  intro p
  exact congrArg σ (StdSimplex.homeomorphI.symm_apply_apply p)

lemma differential_zero (a : X → k) (σ : Simplex X 1) :
    d (fun τ : Simplex X 0 => a (τ (first 0))) σ =
      a (σ (StdSimplex.single 1)) - a (σ (StdSimplex.single 0)) := by
  simp only [d,ordinaryD_apply,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    zero_add,pow_zero,pow_one,one_smul,neg_one_smul]
  rw [sub_eq_add_neg]
  simp only [ContinuousMap.comp_apply,first,onDelta,ContinuousMap.coe_mk,StdSimplex.map_single]
  rfl

theorem zero_on_loops [PathConnectedSpace X] (b : X) (c : Z k X 1)
    (loops : ∀ p : Path b b, eval c (asSimplex p) = 0) : cls c = 0 := by
  let p := fun x => PathConnectedSpace.somePath b x
  let a := fun x => eval c (asSimplex (p x))
  have he (x : X) (f : Path b x) : eval c (asSimplex f) = a x := by
    apply add_right_cancel (b := eval c (asSimplex (p x).symm))
    unfold a
    rw [← concatenate,← concatenate,loops,loops]
  apply (zero_iff _).mpr
  refine ⟨fun σ => a (σ (first 0)),?_⟩
  funext σ
  have hc := he _ ((p _).trans (toPath σ))
  rw [concatenate,path_simplex] at hc
  rw [differential_zero,← hc]
  exact add_sub_cancel_left _ _

variable {G : Type w} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

def productTriangle (f g : C(X,G)) (σ : Simplex X 1) : Simplex G 2 :=
  ⟨fun p => f (σ (left p)) * g (σ (right p)),by fun_prop⟩

lemma product_loop (f g : C(X,G)) (hf : f x = 1) (hg : g x = 1) (c : Z k G 1)
    (p : Path x x) :
    eval c ((f*g).comp (asSimplex p)) =
      eval c (f.comp (asSimplex p)) + eval c (g.comp (asSimplex p)) := by
  let s := asSimplex p
  let t := productTriangle f g s
  have h0 : t.comp (tri 0) = g.comp s := by
    apply ContinuousMap.ext
    intro a
    change f (s (left (tri 0 a))) * g (s (right (tri 0 a))) = _
    rw [left_zero,right_zero,show s (StdSimplex.single 1) = x from asSimplex_target p,hf,one_mul]
    rfl
  have h1 : t.comp (tri 1) = (f*g).comp s := by
    apply ContinuousMap.ext
    intro a
    change f (s (left (tri 1 a))) * g (s (right (tri 1 a))) = _
    rw [left_one,right_one]
    rfl
  have h2 : t.comp (tri 2) = f.comp s := by
    apply ContinuousMap.ext
    intro a
    change f (s (left (tri 2 a))) * g (s (right (tri 2 a))) = _
    rw [left_two,right_two,show s (StdSimplex.single 0) = x from asSimplex_source p,hg,mul_one]
    rfl
  have he := triangle c t
  rwa [h0,h1,h2] at he

theorem product_pull [PathConnectedSpace X] (f g : C(X,G)) (hf : f x = 1) (hg : g x = 1)
    (a : H k G 1) : mapH k (f*g) 1 a = mapH k f 1 a + mapH k g 1 a := by
  obtain ⟨c,rfl⟩ := (D k G).onto 1 (L k G) a
  change cls (pull (f*g) c) = cls (pull f c) + cls (pull g c)
  rw [← map_add,← sub_eq_zero,← map_sub]
  apply zero_on_loops x
  intro p
  exact sub_eq_zero.mpr (product_loop f g hf hg c p)

end Monodromy.Singular.Scalar
