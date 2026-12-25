module

public import ArbitraryMonodromy.FilteredDeck
public import ArbitraryMonodromy.FilteredDeckFibre
public import ArbitraryMonodromy.DescendDeckTurn
public import ArbitraryMonodromy.DescendLoopComponents

@[expose] public section

/-! A based path gives a canonical lift of its endpoint to the labelled
singular set. Homotopy classes with the same initial and final points
are compared in the trivialization used by the local system. -/

noncomputable section
namespace Monodromy.PL.Deck
open CategoryTheory Singular Singular.BasedPath Singular.Fib.RelativeRead LocalSystems
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] (b : X) {n m : ℕ}

def base : Total b := ⟨ContinuousMap.const _ b,rfl⟩

def expand (p : Total b) : Path (base b) p where
  toFun t := ⟨(shrink b).curry (t,p),by
    change p.val (t*0) = b
    rw [mul_zero,p.property]⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (ContinuousMap.ext fun t => by
    change p.val (0*t) = b
    rw [zero_mul,p.property])
  target' := Subtype.ext (ContinuousMap.ext fun t => by
    change p.val (1*t) = p.val t
    rw [one_mul])

def trace (p : Total b) : Path b (endpoint b p) := ⟨p.val,p.property,rfl⟩

lemma trace_eq (p : Total b) :
    (expand b p).map (endpoint b).continuous = trace b p := by
  ext t
  change p.val (t*1) = p.val t
  rw [mul_one]

def hom (p : Total b) : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk (endpoint b p) :=
  (FundamentalGroupoid.map (endpoint b)).map
    (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (expand b p)))

lemma hom_eq (p : Total b) :
    hom b p = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (trace b p)) :=
  congrArg (fun q => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q))
    (trace_eq b p)

lemma hom_edge (s : Simplex (Total b) n) (x y : Delta n) :
    hom b (s x) ≫ edge ((endpoint b).comp s) x y = hom b (s y) := by
  have he : edge ((endpoint b).comp s) x y =
      (FundamentalGroupoid.map (endpoint b)).map (edge s x y) := by
    change Path.Homotopic.Quotient.map (segment x y) ((endpoint b).comp s) = _
    rw [Path.Homotopic.Quotient.map_comp]
    rfl
  have := BasedPath.contractible b
  have hi : Subsingleton (FundamentalGroupoid.mk (base b) ⟶ FundamentalGroupoid.mk (s y)) :=
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient _ _))
  erw [he,hom,hom,← Functor.map_comp]
  exact congrArg (FundamentalGroupoid.map (endpoint b)).map (hi.elim _ _)

variable [PathConnectedSpace X]

def label (p : Total b) : FundamentalGroup X b := loop b (hom b p)

lemma label_face (s : Simplex (Total b) n) (f : Fin (m+1) →o Fin (n+1)) :
    label b (s (onDelta f (first m))) =
      turn b ((endpoint b).comp s) f * label b (s (first n)) := by
  rw [label,label,turn,←loop_comp,hom_edge]

def projection : (Shape.singular (Total b)).Hom (shape b) where
  app n s := ((endpoint b).comp s,label b ((show Simplex (Total b) n from s) (first n)))
  natural s f := Prod.ext rfl (label_face b s f)

lemma forget_projection :
    (forgetMap b).comp (projection b) = Shape.ofMap (endpoint b) := rfl

def pathMap : (forms b).Hom (rationalForms (Total b)) := (projection b).pull

lemma pathMap_forget :
    (pathMap b).comp (forget b) = DGA.pull Cylinder.cone (endpoint b) := rfl

def vertex : (shape b).obj 0 := (ContinuousMap.const _ b,1)

lemma vertex_face (f : Fin (n+1) →o Fin (0+1)) :
    (shape b).face (vertex b) f = (ContinuousMap.const _ b,1) := by
  refine Prod.ext rfl ?_
  change turn b (ContinuousMap.const _ b : Simplex X 0) f * 1 = 1
  rw [Singular.Deck.turn_first b _ f (Fin.ext (by omega)),one_mul]

lemma label_loops (p : Fib.fibre (endpoint b) b) :
    label b p.val = loop b (LoopOps.tag (loops b p)).asHom := by
  rw [label,hom_eq]
  exact (Singular.Deck.loop_cast b (trace b p.val) rfl p.property.symm).symm

lemma label_iff (p : Fib.fibre (endpoint b) b) :
    label b p.val = 1 ↔ loops b p ∈ LoopOps.K b := by
  rw [label_loops]
  change loop b (LoopOps.tag (loops b p)).asHom = 1 ↔ LoopOps.tag (loops b p) = 1
  constructor
  · intro h
    apply CategoryTheory.End.ext
    have e := congrArg CategoryTheory.End.asHom h
    change (LocalSystems.path b _).hom ≫ (LoopOps.tag (loops b p)).asHom ≫
      (LocalSystems.path b _).inv = 𝟙 _ at e
    simpa using congrArg (fun a => (LocalSystems.path b ⟨b⟩).inv ≫ a ≫
      (LocalSystems.path b ⟨b⟩).hom) e
  · intro h
    rw [h]
    exact loop_id b _

end Monodromy.PL.Deck
