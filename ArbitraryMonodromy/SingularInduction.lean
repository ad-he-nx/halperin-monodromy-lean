module

public import ArbitraryMonodromy.SingularFamily
public import ArbitraryMonodromy.SingularSerreLifting

@[expose] public section

/-! Lift a family of homotopies over any semisimplicial set, maintaining
face compatibility by induction on dimension. Each step invokes only
the finite relative simplex lifting property. -/

noncomputable section
namespace Monodromy.Singular.Fib
open Semi
open scoped unitInterval
universe v w z

structure Problem {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (π : C(Y,X)) (S : Semi.{z}) where
  initial : Semi.Map S (singular Y)
  base : Family S X
  covers : ∀ {n} (x : S.obj n) (y : Delta n),
    π ((show Simplex Y n from initial.app x) y) = base.run x (0,y)

namespace Problem
variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {π : C(Y,X)} {S : Semi.{z}} (P : Problem π S) {n : ℕ}

abbrev bottom (x : S.obj n) : Simplex Y n := P.initial.app x

lemma bottom_face (x : S.obj (n+1)) (i : ℕ) (y : Delta n) :
    P.bottom x (δ n i y) = P.bottom (S.face x i) y :=
  DFunLike.congr_fun (show (P.bottom x).comp (δ n i) = P.bottom (S.face x i)
    from P.initial.face x i) y

structure Level (n : ℕ) where
  run : S.obj n → C(I × Delta n,Y)
  start : ∀ x y, run x (0,y) = P.bottom x y
  proj : ∀ x t y, π (run x (t,y)) = P.base.run x (t,y)
  matching : ∀ x : S.obj (n+1), Matching n (fun i => run (S.face x i))

variable (h : SerreLifting π)

def levelZero : P.Level 0 := by
  choose F hf hg using fun x : S.obj 0 =>
    h.point (P.bottom x) (P.base.run x) (P.covers x)
  exact ⟨F,hf,hg,fun _ => trivial⟩

def Level.Extends (L : P.Level n) (M : P.Level (n+1)) : Prop :=
  ∀ x i t y, M.run x (t,δ n i y) = L.run (S.face x i) (t,y)

include h in
lemma next (L : P.Level n) : ∃ M : P.Level (n+1), Level.Extends P L M := by
  choose F hf hg hb using fun x : S.obj (n+1) =>
    h.fill n (P.bottom x) (P.base.run x) (fun i => L.run (S.face x i)) (P.covers x)
      (fun i _ y => (L.start _ y).trans (P.bottom_face x i y).symm)
      (fun i _ t y => (L.proj _ t y).trans (P.base.face x i t y).symm)
      (L.matching x)
  have he (x : S.obj (n+1)) (i : ℕ) (t : I) (y : Delta n) :
      F x (t,δ n i y) = L.run (S.face x i) (t,y) := by
    rcases le_total i (n+1) with hi|hi
    · exact hb x i hi t y
    · rw [S.large x i hi,δ,omit_large n i hi]
      exact hb x _ le_rfl t y
  refine ⟨⟨F,hf,hg,?_⟩,he⟩
  intro x i j le _ t y
  rw [he,he,S.twice x i j le]

def level : (n : ℕ) → P.Level n :=
  Nat.rec (P.levelZero h) (fun _ L => (P.next h L).choose)

lemma level_extends (n : ℕ) : Level.Extends P (P.level h n) (P.level h (n+1)) :=
  (P.next h (P.level h n)).choose_spec

def solution : Family S Y where
  run x := (P.level h _).run x
  face x i t y := P.level_extends h _ x i t y

lemma solution_start (x : S.obj n) (y : Delta n) :
    (P.solution h).run x (0,y) = P.bottom x y := (P.level h n).start x y

lemma solution_proj (x : S.obj n) (t : I) (y : Delta n) :
    π ((P.solution h).run x (t,y)) = P.base.run x (t,y) := (P.level h n).proj x t y

end Problem
end Monodromy.Singular.Fib
