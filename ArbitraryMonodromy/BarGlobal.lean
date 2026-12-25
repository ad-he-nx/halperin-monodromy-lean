module

public import ArbitraryMonodromy.BarObstruction

/-! Detect a quasi-isomorphism on a fibre by comparison on global
sections. The argument is applied to the cone of a natural map. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

structure Global (D : System S) (X : Cx) where
  loc {p : ℕ} (a : S.obj p) : X.Map (D.obj a)
  ext : D.Extend
  vert : D.Vertices
  inj {n : ℕ} {x y : X.obj n} : (∀ p (a : S.obj p), (loc a).app n x = (loc a).app n y) → x=y
  onto {n : ℕ} (v : D.Values n) (h : D.Coherent v) :
    ∃ x : X.obj n, ∀ p (a : S.obj p), (loc a).app n x = v p a

variable {X Y : Cx} {D E : System S} {a : S.obj p} {b : S.obj q}
    (A : Global D X) (B : Global E Y)
    (F : X.Map Y) (f : ∀ {p : ℕ} (a : S.obj p), (D.obj a).Map (E.obj a))

structure Comparison : Prop where
  square : ∀ {p q : ℕ} {a : S.obj p} {b : S.obj q} (g : Ord q p) (e : S.face a g = b)
      (n : ℕ) (x : D.V a n), E.pull e ((f a).app n x) = (f b).app n (D.pull e x)
  equiv : ∀ {p : ℕ} (a : S.obj p) (n : ℕ) (x : X.obj n),
      (B.loc a).app n (F.app n x) = (f a).app n ((A.loc a).app n x)

namespace Comparison
variable {A B F f} (C : Comparison A B F f)

def diagram (C : Comparison A B F f) : System S where
  obj a := (f a).cone
  res g e := Cx.Map.coneMap _ _ (D.res g e) (E.res g e) (C.square g e)
  self a n x := by
    cases n with
    | zero => exact D.self a 0 x
    | succ n =>
      change D.V a (n+1) × E.V a n at x
      exact Prod.ext (D.self a _ x.1) (E.self a _ x.2)
  comp g h e d l n x := by
    cases n with
    | zero => exact D.comp g h e d l _ x
    | succ n => exact Prod.ext (D.comp g h e d l _ x.1) (E.comp g h e d l _ x.2)

lemma extend : C.diagram.Extend := by
  intro p a n v h
  cases n with
  | zero => exact A.ext a 0 v h
  | succ n =>
    obtain ⟨x,hx⟩ := A.ext a (n+1) (fun q k g => (v q k g).1)
      (fun q k g r l j d e => congrArg Prod.fst (h q k g r l j d e))
    obtain ⟨y,hy⟩ := B.ext a n (fun q k g => (v q k g).2)
      (fun q k g r l j d e => congrArg Prod.snd (h q k g r l j d e))
    exact ⟨(x,y),fun q k g => Prod.ext (hx q k g) (hy q k g)⟩

lemma vertices : C.diagram.Vertices := by
  intro p a g
  exact Cx.Map.cone_good _ _ _ _ (C.square g (show S.face a g = _ from rfl))
    (A.vert a g) (B.vert a g)

def restrict (a : S.obj p) : F.cone.Map (C.diagram.obj a) :=
  Cx.Map.coneMap F (f a) (A.loc a) (B.loc a) (C.equiv a)

lemma injective {x y : F.cone.obj n}
    (h : ∀ p (a : S.obj p), (C.restrict a).app n x = (C.restrict a).app n y) : x=y := by
  cases n with
  | zero => exact A.inj h
  | succ n =>
    exact Prod.ext (A.inj fun p a => congrArg Prod.fst (h p a))
      (B.inj fun p a => congrArg Prod.snd (h p a))

lemma surjective (v : C.diagram.Values n) (h : C.diagram.Coherent v) :
    ∃ x : F.cone.obj n, ∀ p (a : S.obj p), (C.restrict a).app n x = v p a := by
  cases n with
  | zero => exact A.onto (n:=0) v h
  | succ n =>
    obtain ⟨x,hx⟩ := A.onto (n:=n+1) (fun p a => (v p a).1)
      (fun p q a b g e => congrArg Prod.fst (h p q a b g e))
    obtain ⟨y,hy⟩ := B.onto (n:=n) (fun p a => (v p a).2)
      (fun p q a b g e => congrArg Prod.snd (h p q a b g e))
    exact ⟨(x,y),fun p a => Prod.ext (hx p a) (hy p a)⟩

include C in
theorem quasi {v : S.obj 0} (hs : S.Based v) (hf : F.Quasi) (a : S.obj p) :
    (f a).Quasi := by
  rw [← Cx.Map.cone_exact]
  refine fun n => System.acyclic C.vertices hs C.extend ?_ n a
  intro m x hx dx w
  obtain ⟨y,hy⟩ := C.surjective x hx
  have dy : F.cone.d m y = 0 := by
    apply C.injective
    intro q b
    rw [Cx.Map.comm,hy,dx,map_zero]
  rw [← hy 0 w]
  exact (C.restrict w).boundary ((F.cone_exact.mpr hf) m y dy)

end Comparison
end Monodromy.PL.Bar
