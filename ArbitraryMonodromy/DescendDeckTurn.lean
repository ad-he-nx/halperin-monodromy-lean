module

public import ArbitraryMonodromy.DescendDeckMotion
public import ArbitraryMonodromy.SingularSemiPrism

@[expose] public section

/-! The first edge in a prism simplex either lies in the lower face
or follows the trajectory of its initial vertex. This determines all
label changes needed for the lifted prism. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems LocalSystems.SimplexData CategoryTheory LoopOps Convexity Fib.RelativeRead
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X) {n m : ℕ}

lemma turn_first (s : Simplex X n) (f : Fin (m+1) →o Fin (n+1)) (h : f 0 = 0) :
    turn b s f = 1 := by
  have he : onDelta f (first m) = first n :=
    (StdSimplex.map_single 0 f).trans (congrArg StdSimplex.single h)
  rw [turn,he,edge_refl,loop_id]

lemma turn_last (s : Simplex X (n+1)) (j : ℕ) :
    turn b s (omitAt n (j+1)) = 1 := by
  apply turn_first
  exact Fin.ext (by rw [omit_val]; simp)

def firstEdge (n : ℕ) := front (show 1+n=n+1 by omega)

lemma firstEdge_val (n : ℕ) (i : Fin 2) : (firstEdge n i).val = i.val := rfl

lemma turn_zero (s : Simplex X (n+1)) :
    turn b s (omitAt n 0) =
      turn b (s.comp (onDelta (firstEdge n))) (vertex 1) := by
  have h := turn_comp b s (firstEdge n) (vertex 1)
  rw [turn_first b s (firstEdge n) (by rfl),mul_one] at h
  rw [← h]
  have he : onDelta (omitAt n 0) (first n) =
      onDelta ((firstEdge n).comp (vertex 1)) (first 0) := by
    refine (StdSimplex.map_single 0 (omitAt n 0)).trans ?_
    exact (StdSimplex.map_single 0 ((firstEdge n).comp (vertex 1))).symm
  rw [turn,turn,he]

lemma loop_cast {x y x' y' : X} (p : Path x y) (hx : x' = x) (hy : y' = y) :
    loop b (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (p.cast hx hy))) =
      loop b (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) := by
  subst x' y'
  rfl

lemma turn_path {x y : X} (p : Path x y) :
    turn b (asSimplex p) (vertex 1) =
      loop b (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) := by
  rw [turn,onDelta_vertex,ContinuousMap.const_apply,first,edge_asSimplex,loop_cast]

variable (E : Motion X)
open Prism

omit [PathConnectedSpace X] in
lemma prism_zero (s : Simplex X n) :
    (prism E s 0).comp (onDelta (firstEdge n)) = asSimplex (trajectory E (s (first n))) := by
  have ht := onDelta_comp (time n 0) (firstEdge n)
  have hs := onDelta_comp (space n 0) (firstEdge n)
  rw [show (time n 0).comp (firstEdge n) = OrderHom.id by
    ext x; fin_cases x <;> rfl,onDelta_id] at ht
  rw [show (space n 0).comp (firstEdge n) = OrderHom.const _ 0 by
    ext x; fin_cases x <;> rfl] at hs
  apply ContinuousMap.ext
  intro t
  change E (StdSimplex.homeomorphI (((onDelta _).comp _) t),s (((onDelta _).comp _) t)) = _
  rw [←ht,←hs]
  change E (StdSimplex.homeomorphI t,s (StdSimplex.map (fun _ => 0) t)) = _
  rw [StdSimplex.map_const]
  rfl

omit [PathConnectedSpace X] in
lemma prism_more (s : Simplex X (n+1)) (i : ℕ) :
    (prism E s (i+1)).comp (onDelta (firstEdge (n+1))) =
      s.comp (onDelta (firstEdge n)) := by
  have ht := onDelta_comp (time (n+1) (i+1)) (firstEdge (n+1))
  have hs := onDelta_comp (space (n+1) (i+1)) (firstEdge (n+1))
  rw [show (time (n+1) (i+1)).comp (firstEdge (n+1)) = OrderHom.const _ 0 by
    ext x
    simp only [OrderHom.comp_coe, Function.comp_apply,time_val,firstEdge_val]
    change _ = 0
    exact ite_eq_left (show x.val ≤ i+1 by omega)] at ht
  rw [show (space (n+1) (i+1)).comp (firstEdge (n+1)) = firstEdge n by
    ext x
    simp only [OrderHom.comp_coe, Function.comp_apply,space_val,firstEdge_val]
    exact ite_eq_left (show x.val ≤ min (i+1) (n+1) by omega)] at hs
  apply ContinuousMap.ext
  intro t
  change E (StdSimplex.homeomorphI (((onDelta _).comp _) t),s (((onDelta _).comp _) t)) = _
  rw [←ht,←hs]
  change E (StdSimplex.homeomorphI (StdSimplex.map (fun _ => 0) t),s _) = _
  rw [StdSimplex.map_const,StdSimplex.homeomorphI_single_zero]
  exact E.map_zero_left _

lemma prism_turn (s : Simplex X n) :
    turn b (prism E s 0) (omitAt n 0) = tag (trajectory E b) := by
  rw [turn_zero,prism_zero,turn_path]
  exact motion_turn E b _

lemma prism_turn_more (s : Simplex X (n+1)) (i j : ℕ) :
    turn b (prism E s (i+1)) (omitAt (n+1) j) = turn b s (omitAt n j) := by
  cases j with
  | zero => rw [turn_zero,prism_more,turn_zero b s]
  | succ j => rw [turn_last,turn_last]

end Monodromy.Singular.Deck
