module

public import ArbitraryMonodromy.SingularSemiPrism

@[expose] public section

/-! A continuous homotopy on each simplex, compatible with the face
operators, gives a semisimplicial prism homotopy. -/

noncomputable section
namespace Monodromy.Singular.Semi
open scoped unitInterval
universe v w z

structure Family (S : Semi.{v}) (Y : Type w) [TopologicalSpace Y] where
  run : ∀ {n}, S.obj n → C(I × Delta n,Y)
  face : ∀ {n} (x : S.obj (n+1)) (i : ℕ) (t : I) (y : Delta n),
    run x (t,δ n i y) = run (S.face x i) (t,y)

namespace Family
variable {S : Semi.{v}} {T : Semi.{z}} {Y : Type w} [TopologicalSpace Y]
    (H : Family S Y) {n : ℕ}

def atTime (t : I) : Map S (singular Y) where
  app x := ⟨fun y => H.run x (t,y),by fun_prop⟩
  face x i := ContinuousMap.ext fun y => H.face x i t y

def pre (f : Map T S) : Family T Y where
  run x := H.run (f.app x)
  face x i t y := by rw [H.face,f.face]

def reverse : Family S Y where
  run x := ⟨fun p => H.run x (unitInterval.symm p.1,p.2),by fun_prop⟩
  face x i t y := H.face x i _ y

def cylinder (x : S.obj n) : ContinuousMap.Homotopy
    (show Simplex Y n from (H.atTime 0).app x)
    (show Simplex Y n from (H.atTime 1).app x) where
  toContinuousMap := H.run x
  map_zero_left _ := rfl
  map_one_left _ := rfl

def cell (x : S.obj n) (i : ℕ) : Simplex Y (n+1) :=
  Prism.prism (H.cylinder x) (ContinuousMap.id (Delta n)) i

lemma prism_face (x : S.obj (n+1)) (i j : ℕ) :
    Prism.prism (H.cylinder x) ((ContinuousMap.id _).comp (δ n j)) i =
      H.cell (S.face x j) i := by
  apply ContinuousMap.ext
  intro y
  exact H.face x j _ _

def prism : PrismData (H.atTime 0) (H.atTime 1) where
  cell x i := H.cell x i
  left x _ _ hi hj := (Prism.left (H.cylinder x) (ContinuousMap.id _) hi hj).trans
    (H.prism_face x _ _)
  right x _ _ hi hj := (Prism.right (H.cylinder x) (ContinuousMap.id _) hi hj).trans
    (H.prism_face x _ _)
  middle x _ hi := Prism.middle (H.cylinder x) (ContinuousMap.id _) hi
  start x := Prism.start (H.cylinder x) (ContinuousMap.id _)
  stop x := Prism.stop (H.cylinder x) (ContinuousMap.id _)

def prismOf (f g : Map S (singular Y))
    (start : ∀ {n} (x : S.obj n) (y : Delta n),
      H.run x (0,y) = (show Simplex Y n from f.app x) y)
    (stop : ∀ {n} (x : S.obj n) (y : Delta n),
      H.run x (1,y) = (show Simplex Y n from g.app x) y) : PrismData f g where
  cell x i := H.cell x i
  left x := H.prism.left x
  right x := H.prism.right x
  middle x := H.prism.middle x
  start x := (H.prism.start x).trans (ContinuousMap.ext (stop x))
  stop x := (H.prism.stop x).trans (ContinuousMap.ext (start x))

end Family

namespace PrismData
variable {S : Semi.{v}} {T : Semi.{w}} {U : Semi.{z}} {f g : Map S T}

def ofInjective (m : Map T U) (inj : ∀ n : ℕ, Function.Injective (m.app (n := n)))
    (P : PrismData (m.comp f) (m.comp g)) (cell : ∀ {n}, S.obj n → ℕ → T.obj (n+1))
    (he : ∀ {n} (x : S.obj n) i, m.app (cell x i) = P.cell x i) : PrismData f g where
  cell := cell
  left x _ _ hi hj := by apply inj; rw [← m.face,he,P.left x hi hj,he]
  right x _ _ hi hj := by apply inj; rw [← m.face,he,P.right x hi hj,he]
  middle x _ hi := by apply inj; rw [← m.face,← m.face,he,he,P.middle x hi]
  start x := by apply inj; rw [← m.face,he]; exact P.start x
  stop x := by apply inj; rw [← m.face,he]; exact P.stop x

end PrismData
end Monodromy.Singular.Semi
