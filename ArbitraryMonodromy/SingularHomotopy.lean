module

public import ArbitraryMonodromy.SingularOrdinary

@[expose] public section

/-! Ordinary singular cohomology and its pullbacks, homotopy invariance
and the induced isomorphism for a homotopy equivalence. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {Z : Type z} [TopologicalSpace Z]
    (V : ModuleCat.{u} k) {n : ℕ}

abbrev Ordinary (X : Type v) [TopologicalSpace X] (n : ℕ) :=
  (D k X).Group n (constant X V)

def induce (f : ContinuousMap X Y) (n : ℕ) : Ordinary V Y n →ₗ[k] Ordinary V X n :=
  preH f (constant Y V) n

lemma induce_toH (f : ContinuousMap X Y) (x : (D k Y).cycles n (constant Y V)) :
    induce V f n ((D k Y).toH n _ x) =
      (D k X).toH n (constant X V) (preCycles f (constant Y V) n x) := rfl

theorem induce_id (X : Type v) [TopologicalSpace X] (n : ℕ) :
    induce V (ContinuousMap.id X) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (D k X).onto n (constant X V) x
  rw [induce_toH]
  rfl

theorem induce_comp (g : ContinuousMap Y Z) (f : ContinuousMap X Y) (n : ℕ) :
    induce V (g.comp f) n = (induce V f n).comp (induce V g n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (D k Z).onto n (constant Z V) x
  rw [induce_toH,LinearMap.comp_apply,induce_toH,induce_toH]
  rfl

theorem induce_homotopic {f g : ContinuousMap X Y} (h : f.Homotopic g) (n : ℕ) :
    induce V f n = induce V g n := by
  obtain ⟨H⟩ := h
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (D k Y).onto n (constant Y V) x
  rw [induce_toH,induce_toH]
  have hz : ordinaryD V Y n z.val = 0 := z.property
  cases n with
  | zero =>
    apply congrArg ((D k X).toH _ _)
    apply Subtype.ext
    apply funext
    intro σ
    have Hσ := Prism.zero H (V := V) z.val σ
    rw [hz,map_zero] at Hσ
    exact (sub_eq_zero.mp Hσ.symm).symm
  | succ n =>
    symm
    rw [← sub_eq_zero,← map_sub,CochainData.zero_iff]
    refine ⟨Prism.K H V n z.val,?_⟩
    apply funext
    intro σ
    have Hσ := Prism.homotopy H (V := V) (n := n) z.val σ
    rw [hz,map_zero,Pi.zero_apply,zero_add] at Hσ
    exact Hσ

def homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Ordinary V Y n ≃ₗ[k] Ordinary V X n :=
  LinearEquiv.ofLinearMap (induce V e.toFun n) (induce V e.invFun n)
    (by rw [← induce_comp,induce_homotopic V e.left_inv,induce_id])
    (by rw [← induce_comp,induce_homotopic V e.right_inv,induce_id])

abbrev H (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
  Ordinary (ModuleCat.of k k) X n

abbrev mapH (k : Type u) [Field k] (f : ContinuousMap X Y) (n : ℕ) :
    H k Y n →ₗ[k] H k X n := induce (ModuleCat.of k k) f n

def scalarPair (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :
    Pair (constant X (ModuleCat.of k k)) (constant X (ModuleCat.of k k))
      (constant X (ModuleCat.of k k)) where
  bil _ := LinearMap.mul k k
  natural _ _ _ := rfl

def cupH {a b : ℕ} : H k X a →ₗ[k] H k X b →ₗ[k] H k X (a+b) :=
  (D k X).natCup (scalarPair k X) a b (a+b) rfl

theorem mapH_cup (f : ContinuousMap X Y) {a b : ℕ} (x : H k Y a) (y : H k Y b) :
    mapH k f (a+b) (cupH x y) = cupH (mapH k f a x) (mapH k f b y) :=
  preH_cup f (scalarPair k Y) rfl x y

end Monodromy.Singular
