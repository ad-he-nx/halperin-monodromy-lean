module

public import ArbitraryMonodromy.DescendLoops
public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! A one-cocycle defines an additive functional on the fundamental group.
For invariance under path homotopy, pull back to the contractible square
and evaluate a primitive at its four corners. -/

noncomputable section
namespace Monodromy.Singular.Scalar
open LocalSystems.SimplexData Convexity
open scoped unitInterval
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {x y : X}

lemma primitive_points (c : Z k X 1) (h : cls c = 0) :
    ∃ a : X → k, ∀ u : Simplex X 1,
      eval c u = a (u (StdSimplex.single 1)) - a (u (StdSimplex.single 0)) := by
  obtain ⟨v,hv⟩ := (zero_iff c).mp h
  let a := fun x => v (ContinuousMap.const _ x)
  have e : v = fun u => a (u (first 0)) :=
    funext fun u => (point_simplex (L := L k X) v u).symm
  rw [e] at hv
  exact ⟨a,fun u => (congrFun hv.symm u).trans (differential_zero a u)⟩

lemma eval_loop_zero (c : Z k X 1) (h : cls c = 0) (p : Path x x) :
    eval c (asSimplex p) = 0 := by
  obtain ⟨a,ha⟩ := primitive_points c h
  rw [ha,asSimplex_source,asSimplex_target,sub_self]

lemma eval_const (c : Z k X 1) (x : X) : eval c (ContinuousMap.const _ x) = 0 := by
  have e := triangle c (ContinuousMap.const _ x)
  exact (add_left_cancel ((add_zero (eval c (ContinuousMap.const _ x))).trans e)).symm

lemma square_contractible : ContractibleSpace (I × I) := by
  let h : ContinuousMap.Homotopy (ContinuousMap.const (I × I) (0,0))
      (ContinuousMap.id (I × I)) :=
    { toFun := fun p => (p.1 * p.2.1,p.1 * p.2.2)
      continuous_toFun := by
        apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
      map_zero_left := by simp
      map_one_left := by simp }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨h.symm⟩⟩

lemma eval_homotopic (c : Z k X 1) {p q : Path x y} (e : p.Homotopic q) :
    eval c (asSimplex p) = eval c (asSimplex q) := by
  obtain ⟨F⟩ := e
  have := square_contractible
  let h : C(I × I,X) := F.toContinuousMap
  obtain ⟨a,ha⟩ := primitive_points (pull h c) (Fib.Contractible.positive _)
  let hor (t : I) : Simplex (I × I) 1 :=
    ⟨fun s => (t,StdSimplex.homeomorphI s),by fun_prop⟩
  let ver (t : I) : Simplex (I × I) 1 :=
    ⟨fun s => (StdSimplex.homeomorphI s,t),by fun_prop⟩
  have he (u : Simplex (I × I) 1) : eval c (h.comp u) =
      a (u (StdSimplex.single 1)) - a (u (StdSimplex.single 0)) := ha u
  have h0 := he (hor 0)
  have h1 := he (hor 1)
  have v0 := he (ver 0)
  have v1 := he (ver 1)
  rw [show h.comp (hor 0) = asSimplex p from
    ContinuousMap.ext fun _ => F.apply_zero _] at h0
  rw [show h.comp (hor 1) = asSimplex q from
    ContinuousMap.ext fun _ => F.apply_one _] at h1
  rw [show h.comp (ver 0) = ContinuousMap.const _ x from
    ContinuousMap.ext fun _ => F.source _,eval_const] at v0
  rw [show h.comp (ver 1) = ContinuousMap.const _ y from
    ContinuousMap.ext fun _ => F.target _,eval_const] at v1
  simp only [hor,ver,ContinuousMap.coe_mk] at h0 h1 v0 v1
  rw [StdSimplex.homeomorphI_single_zero,StdSimplex.homeomorphI_single_one] at h0 h1 v0 v1
  rw [h0,h1,sub_eq_zero.mp v0.symm,sub_eq_zero.mp v1.symm]

def pathValue (c : Z k X 1) : Path.Homotopic.Quotient x y → k :=
  Quotient.lift (fun p => eval c (asSimplex p)) (fun _ _ h => eval_homotopic c h)

def periods (x : X) (c : Z k X 1) : Additive (FundamentalGroup X x) →+ k where
  toFun g := pathValue c g.toMul.toPath
  map_zero' := eval_const c x
  map_add' g h := by
    change pathValue c (h.toMul.toPath.trans g.toMul.toPath) =
      pathValue c g.toMul.toPath + pathValue c h.toMul.toPath
    obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.toPath
    obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective h.toMul.toPath
    rw [←hp,←hq,add_comm]
    exact concatenate c q p

end Monodromy.Singular.Scalar
