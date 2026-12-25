module

public import ArbitraryMonodromy.FilteredDeckEndpoint
public import ArbitraryMonodromy.FilteredDeckPart
public import ArbitraryMonodromy.DescendScalarFace

@[expose] public section

/-! All face restrictions induce quasi-isomorphisms on the labelled
lifts of a simplex, even for infinitely many path components. -/

noncomputable section
namespace Monodromy.PL
open Singular Singular.BasedPath

namespace Shape
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n p q : ℕ}

def lifts (π : C(Y,X)) (s : Simplex X p) : Shape where
  obj := Lift π s
  face := Lift.face
  face_id := Lift.face_id
  face_comp := Lift.face_face

def liftsSub (π : C(Y,X)) (s : Simplex X p) (f : Fin (q+1) →o Fin (p+1)) :
    (lifts π (s.comp (onDelta f))).Hom (lifts π s) where
  app _ := Lift.sub f
  natural _ _ := rfl

theorem lifts_bijective {π : C(Y,X)} (h : Fib.SerreLifting π)
    (s : Simplex X p) (f : Fin (q+1) →o Fin (p+1)) (n : ℕ) :
    Function.Bijective ((liftsSub π s f).pullH n) := by
  have he : (liftsSub π s f).pullH n = Lift.subH π s f (ModuleCat.of ℚ ℚ) n := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := (lifts π s).D.onto n _ x
    rfl
  rw [he]
  exact h.sub_bijective s f _ n

end Shape

namespace Deck
open Shape
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X) {n p q : ℕ}

lemma face_injective {s t : (shape b).obj n} (e : s.1 = t.1)
    (f : Fin (q+1) →o Fin (n+1)) (h : (shape b).face s f = (shape b).face t f) : s = t := by
  rcases s with ⟨a,g⟩
  rcases t with ⟨a',g'⟩
  change a = a' at e
  subst a'
  exact Prod.ext rfl (mul_left_cancel (show Fib.RelativeRead.turn b a f * g =
    Fib.RelativeRead.turn b a f * g' from congrArg Prod.snd h))

variable (s : (shape b).obj p)

def unlabel : (Fibre (projection b) s).Hom (lifts (endpoint b) s.1) where
  app _ a := ⟨a.val.1,a.val.2,congrArg Prod.fst a.property⟩
  natural _ _ := rfl

lemma mem_unlabel (a : Lift (endpoint b) s.1 n) :
    a ∈ Set.range ((unlabel b s).app n) ↔
      (projection b).app n a.σ = (shape b).face s a.θ :=
  ⟨by rintro ⟨u,rfl⟩; exact u.property,fun h => ⟨⟨(a.θ,a.σ),h⟩,rfl⟩⟩

lemma component : (unlabel b s).Component where
  inj _ := by
    intro a a' h
    exact Subtype.ext (Prod.ext (congrArg Lift.θ h) (congrArg Lift.σ h))
  closed := by
    intro n m a f h
    let x : Lift (endpoint b) s.1 n := a
    apply (mem_unlabel b s x).mpr
    apply face_injective b x.eqn f
    have e := (mem_unlabel b s (x.face f)).mp h
    change (projection b).app m ((singular _).face x.σ f) =
      (shape b).face s (x.θ.comp f) at e
    erw [Hom.natural,← face_comp] at e
    exact e

lemma unlabel_square (f : Fin (q+1) →o Fin (p+1)) :
    (liftsSub (endpoint b) s.1 f).comp (unlabel b ((shape b).face s f)) =
      (unlabel b s).comp (Fibre.sub (projection b) s f) := rfl

lemma unlabel_sub (f : Fin (q+1) →o Fin (p+1)) (n : ℕ)
    (a : Lift (endpoint b) (s.1.comp (onDelta f)) n)
    (ha : Lift.sub f a ∈ Set.range ((unlabel b s).app n)) :
    a ∈ Set.range ((unlabel b ((shape b).face s f)).app n) := by
  apply (mem_unlabel b ((shape b).face s f) a).mpr
  rw [face_comp]
  exact (mem_unlabel b s (Lift.sub f a)).mp ha

theorem sub_bijective (f : Fin (q+1) →o Fin (p+1)) (n : ℕ) :
    Function.Bijective ((Fibre.sub (projection b) s f).pullH n) :=
  (component b ((shape b).face s f)).bijective (component b s)
    (Fibre.sub (projection b) s f) (liftsSub (endpoint b) s.1 f)
    (unlabel_square b s f) (unlabel_sub b s f) n
    (lifts_bijective (disk b).serre s.1 f n)

theorem sub_quasi (f : Fin (q+1) →o Fin (p+1)) :
    (Fibre.sub (projection b) s f).pull.QuasiIso :=
  Hom.quasiIso _ (sub_bijective b s f)

end Deck
end Monodromy.PL
