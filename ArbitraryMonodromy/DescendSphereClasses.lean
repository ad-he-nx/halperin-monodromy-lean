module

public import ArbitraryMonodromy.DescendCubeSphere
public import ArbitraryMonodromy.SingularHigherMap

@[expose] public section

/-! The cubical homotopy group as based homotopy classes of sphere maps,
naturally in the target space. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open scoped unitInterval Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {n : ℕ}

theorem sphereMap_iff (p q : ↥(GenLoop (Fin (n+2)) X x)) :
    GenLoop.Homotopic p q ↔ (sphereMap p).HomotopicRel (sphereMap q) {pt n} := by
  refine ⟨sphereMap_rel p q,?_⟩
  rintro ⟨F⟩
  exact ⟨{
    toFun z := F (z.1,quot n z.2)
    continuous_toFun := F.continuous.comp (product n).continuous
    map_zero_left u := (F.map_zero_left _).trans (sphereMap_apply p u)
    map_one_left u := (F.map_one_left _).trans (sphereMap_apply q u)
    prop' t u hu := (F.eq_fst t (show quot n u ∈ ({pt n} : Set (S n)) from
      quot_boundary n u hu)).trans (sphereMap_apply p u) }⟩

abbrev Based (x : X) (n : ℕ) := {f : C(S n,X) // f (pt n) = x}

def basedSetoid (x : X) (n : ℕ) : Setoid (Based x n) where
  r f g := f.val.HomotopicRel g.val {pt n}
  iseqv := ⟨fun _ => .refl _,fun h => h.symm,fun h k => h.trans k⟩

abbrev Classes (x : X) (n : ℕ) := Quotient (basedSetoid x n)

def classes (x : X) (n : ℕ) : π_ (n+2) X x ≃ Classes x n :=
  Quotient.congr (basedEquiv x n) (sphereMap_iff (n := n))

def post (f : C(X,Y)) (x : X) (n : ℕ) : Classes x n → Classes (f x) n :=
  Quotient.map (fun p : Based x n => (⟨f.comp p.val,congrArg f p.property⟩ : Based (f x) n))
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

lemma sphereMap_push (f : C(X,Y)) (p : ↥(GenLoop (Fin (n+2)) X x)) :
    sphereMap (Hurewicz.push f p) = f.comp (sphereMap p) := by
  apply ContinuousMap.ext
  intro y
  obtain ⟨u,rfl⟩ := quot_surjective n y
  rw [ContinuousMap.comp_apply,sphereMap_apply,sphereMap_apply]
  rfl

theorem classes_natural (f : C(X,Y)) (p : π_ (n+2) X x) :
    classes (f x) n (Hurewicz.higher f x (Fin (n+2)) p) =
      post f x n (classes x n p) := by
  obtain ⟨p⟩ := p
  apply congrArg (Quotient.mk (basedSetoid (f x) n))
  exact Subtype.ext (sphereMap_push f p)

end Monodromy.Singular.Sphere
