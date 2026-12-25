module

public import ArbitraryMonodromy.SingularSerreLifting

@[expose] public section

/-! The ordinary Serre homotopy lifting property, tested on all finite
cubes. The standard simplex and its prism are retracts of such cubes.
These retracts give unbased homotopy lifting on both parameter spaces. -/

noncomputable section
namespace Monodromy.Singular.Fib
open Convexity
open scoped unitInterval
universe v w

abbrev Cube (n : ℕ) := Fin n → I

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]

def LiftsOver (π : C(Y,X)) (A : Type) [TopologicalSpace A] : Prop :=
  ∀ (f : C(A,Y)) (g : C(I × A,X)), (∀ a, π (f a) = g (0,a)) →
    ∃ F : C(I × A,Y), (∀ a, F (0,a) = f a) ∧ ∀ t a, π (F (t,a)) = g (t,a)

/-- A Serre fibration in the usual finite-cube definition, including the point. -/
def DiskLifting (π : C(Y,X)) : Prop := ∀ n : ℕ, LiftsOver π (Cube n)

lemma LiftsOver.retract {π : C(Y,X)} {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : LiftsOver π B) (i : C(A,B)) (r : C(B,A)) (e : ∀ a, r (i a) = a) : LiftsOver π A := by
  intro f g h₀
  let G : C(I × B,X) := ⟨fun p => g (p.1,r p.2),by fun_prop⟩
  obtain ⟨F,start,covers⟩ := h (f.comp r) G (fun b => h₀ (r b))
  refine ⟨⟨fun p => F (p.1,i p.2),by fun_prop⟩,fun a => ?_,fun t a => ?_⟩
  · exact (start _).trans (congrArg f (e a))
  · exact (covers t _).trans (congrArg (fun x => g (t,x)) (e a))

namespace Cube
variable {n : ℕ}

def embed (n : ℕ) : C(Delta n,Cube (n+1)) where
  toFun x i := ⟨x.weights i,StdSimplex.weights_nonneg i,by
    rw [← x.total_of_fintype]
    exact Finset.single_le_sum (fun j _ => StdSimplex.weights_nonneg j) (Finset.mem_univ i)⟩
  continuous_toFun := continuous_pi fun i =>
    (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _

def increase (x : Fin (n+1) → I) : ℝ := max 1 (∑ i, (x i:ℝ))

lemma pos (x : Cube (n+1)) : 0 < increase x :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

def project (n : ℕ) : C(Cube (n+1),Delta n) where
  toFun x := {
    weights := Finsupp.equivFunOnFinite.symm (fun i =>
      ((x i:ℝ) + if i = 0 then increase x - ∑ j, (x j:ℝ) else 0) / increase x)
    nonneg i := by
      change 0 ≤ ((x i:ℝ) + if i = 0 then increase x - ∑ j, (x j:ℝ) else 0) / increase x
      refine div_nonneg (add_nonneg (unitInterval.nonneg _) ?_) (pos x).le
      split
      · exact sub_nonneg.mpr (le_max_right _ _)
      · exact le_rfl
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      change (∑ i, ((x i:ℝ) + if i = 0 then increase x - ∑ j, (x j:ℝ) else 0) /
        increase x) = 1
      simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
      simp [add_sub_cancel,mul_inv_cancel₀ (pos x).ne']
  }
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
    apply continuous_pi
    intro i
    change Continuous (fun x : Cube (n+1) =>
      ((x i:ℝ) + if i = 0 then increase x - ∑ j, (x j:ℝ) else 0) / increase x)
    have hc : Continuous (fun x : Cube (n+1) => increase x) := by unfold increase; fun_prop
    refine Continuous.div ?_ hc (fun x => (pos x).ne')
    by_cases e : i = 0 <;> simp only [e,ite_true,ite_false] <;> fun_prop

lemma project_embed (x : Delta n) : project n (embed n x) = x := by
  have he : increase (embed n x) = 1 := by
    change max 1 (∑ i, x.weights i) = 1
    rw [x.total_of_fintype,max_self]
  apply StdSimplex.ext
  apply Finsupp.ext
  intro i
  change (x.weights i + if i = 0 then increase (embed n x) - ∑ j, x.weights j else 0) /
    increase (embed n x) = _
  simp [he]

def prismEmbed (n : ℕ) : C(I × Delta n,Cube (n+2)) where
  toFun p := Fin.cases p.1 (embed n p.2)
  continuous_toFun := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i =>
      simp only [Fin.cases_succ]
      fun_prop

def prismProject (n : ℕ) : C(Cube (n+2),I × Delta n) where
  toFun u := (u 0,project n (fun i => u i.succ))

lemma prismProject_embed (p : I × Delta n) :
    prismProject n (prismEmbed n p) = p := by
  refine Prod.ext rfl ?_
  change project n (fun i => Fin.cases p.1 (embed n p.2) i.succ) = _
  simp only [Fin.cases_succ,project_embed]

end Cube

namespace DiskLifting
variable {π : C(Y,X)} (h : DiskLifting π)
include h

theorem simplex (n : ℕ) : LiftsOver π (Delta n) :=
  (h _).retract (Cube.embed n) (Cube.project n) Cube.project_embed

theorem prism (n : ℕ) : LiftsOver π (I × Delta n) :=
  (h _).retract (Cube.prismEmbed n) (Cube.prismProject n) Cube.prismProject_embed

end DiskLifting
end Monodromy.Singular.Fib
