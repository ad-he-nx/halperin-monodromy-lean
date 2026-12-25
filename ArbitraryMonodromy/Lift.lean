module

public import ArbitraryMonodromy.SingularOver

@[expose] public section

/-! The simplicial pullback over an abstract base simplex, with its map to the topological pullback. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}

@[ext] structure Lift (π : C(Y,X)) (s : Simplex X p) (n : ℕ) where
  θ : Fin (n+1) →o Fin (p+1)
  σ : Simplex Y n
  eqn : π.comp σ = s.comp (onDelta θ)

namespace Lift

def face (a : Lift π s n) (f : Fin (m+1) →o Fin (n+1)) : Lift π s m :=
  ⟨a.θ.comp f,a.σ.comp (onDelta f),by
    rw [onDelta_comp,← ContinuousMap.comp_assoc,a.eqn,ContinuousMap.comp_assoc]⟩

lemma face_id (a : Lift π s n) : a.face OrderHom.id = a := by
  apply Lift.ext
  · rfl
  · change a.σ.comp _ = _
    rw [onDelta_id]
    rfl

lemma face_face (a : Lift π s n) (g : Fin (m+1) →o Fin (n+1))
    (f : Fin (b+1) →o Fin (m+1)) : (a.face g).face f = a.face (g.comp f) := by
  apply Lift.ext
  · rfl
  · change (a.σ.comp (onDelta g)).comp (onDelta f) = a.σ.comp (onDelta (g.comp f))
    rw [onDelta_comp]
    rfl

def sub (f : Fin (m+1) →o Fin (p+1)) (a : Lift π (s.comp (onDelta f)) n) : Lift π s n :=
  ⟨f.comp a.θ,a.σ,by rw [a.eqn,onDelta_comp,ContinuousMap.comp_assoc]⟩

lemma sub_face (f : Fin (m+1) →o Fin (p+1)) (a : Lift π (s.comp (onDelta f)) n)
    (g : Fin (b+1) →o Fin (n+1)) : (sub f a).face g = sub f (a.face g) := rfl

def incl (a : Lift π s n) : Simplex (Fib.Over π s) n where
  toFun x := ⟨(onDelta a.θ x,a.σ x),DFunLike.congr_fun a.eqn x⟩

lemma incl_face (a : Lift π s n) (f : Fin (m+1) →o Fin (n+1)) :
    (a.face f).incl = a.incl.comp (onDelta f) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change (onDelta (a.θ.comp f) x,_) = _
  rw [onDelta_comp]
  rfl

end Lift

end Monodromy.Singular
