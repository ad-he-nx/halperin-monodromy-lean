module

public import ArbitraryMonodromy.CupCover
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! A finite-group quotient regular over one member A of a two-set
cover. Every simplex there lifts. Two lifts already differ by one
group element because they agree at one vertex after translation. -/

noncomputable section
namespace Monodromy.Singular.Orbit
open Scalar
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

def action (g : G) : C(X,X) := ⟨fun x => g • x,continuous_const_smul g⟩

structure Cover (k : Type u) [Field k] (G : Type z) [Group G] [MulAction G X]
    (π : C(X,Y)) (A B : Set Y) : Prop where
  onto : Function.Surjective π
  fibres : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y
  first_open : IsOpen A
  second_open : IsOpen B
  cover : A ∪ B = Set.univ
  lift : IsCoveringMap (A.restrictPreimage π)
  down : ∀ n : ℕ, Subsingleton (H k B (n+1))
  up : ∀ n : ℕ, Subsingleton (H k (π ⁻¹' B) (n+1))
  path : ∀ x y : π ⁻¹' B, Joined (B.restrictPreimage π x) (B.restrictPreimage π y) →
    ∃ (g : G) (hg : g • y.val ∈ π ⁻¹' B), Joined x ⟨g • y.val,hg⟩

def narrow (σ : Simplex X n) {V : Set X} (h : Set.range σ ⊆ V) : Simplex V n :=
  ⟨fun p => ⟨σ p,h ⟨p,rfl⟩⟩,σ.continuous.subtype_mk _⟩

lemma inside (σ : Simplex X n) (π : C(X,Y)) (A : Set Y) :
    Set.range (π.comp σ) ⊆ A ↔ Set.range σ ⊆ π ⁻¹' A :=
  ⟨fun h _ ⟨p,hp⟩ => hp ▸ h ⟨p,rfl⟩,fun h _ ⟨p,hp⟩ => hp ▸ h ⟨p,rfl⟩⟩

namespace Cover
variable (h : Cover k G π A B)
include h

omit [ContinuousConstSMul G X] in
lemma translate (g : G) (x : X) : π (g • x) = π x :=
  ((h.fibres x _).mpr ⟨g,rfl⟩).symm

lemma comp_action (g : G) : π.comp (action g) = π :=
  ContinuousMap.ext (h.translate g)

omit [ContinuousConstSMul G X] in
lemma simplex (σ : Simplex Y n) (ha : Set.range σ ⊆ A) :
    ∃ τ : Simplex X n, π.comp τ = σ := by
  let s := narrow σ ha
  obtain ⟨x,hx⟩ := h.onto (σ (first n))
  let a : π ⁻¹' A := ⟨x,show π x ∈ A from hx.symm ▸ ha ⟨_,rfl⟩⟩
  let f : C(Delta n,π ⁻¹' A) := .const _ a
  let g : C(unitInterval × Delta n,A) := ⟨fun p => s ((contraction n).symm p),by fun_prop⟩
  have e (p) : g (0,p) = A.restrictPreimage π (f p) := by
    change s ((contraction n).symm (0,p)) = _
    rw [ContinuousMap.Homotopy.apply_zero]
    exact Subtype.ext hx.symm
  let F := h.lift.liftHomotopy g f e
  refine ⟨⟨fun p => (F (1,p)).val,by fun_prop⟩,ContinuousMap.ext fun p => ?_⟩
  have he : A.restrictPreimage π (F (1,p)) = s ((contraction n).symm (1,p)) :=
    congrFun (h.lift.liftHomotopy_lifts g f e) (1,p)
  rw [ContinuousMap.Homotopy.apply_one] at he
  exact congrArg Subtype.val he

lemma orbit (σ τ : Simplex X n) (ha : Set.range (π.comp σ) ⊆ A)
    (e : π.comp σ = π.comp τ) : ∃ g : G, (action g).comp σ = τ := by
  obtain ⟨g,hg⟩ := (h.fibres _ _).mp (ContinuousMap.congr_fun e (first n))
  have ee : π.comp ((action g).comp σ) = π.comp τ := by
    rw [← ContinuousMap.comp_assoc,h.comp_action,e]
  let a := narrow ((action g).comp σ) ((inside _ π A).mp (by rwa [ee,← e]))
  let b := narrow τ ((inside _ π A).mp (by rwa [← e]))
  have := contractible n
  have he : A.restrictPreimage π ∘ a = A.restrictPreimage π ∘ b :=
    funext fun p => Subtype.ext (ContinuousMap.congr_fun ee p)
  have he' := h.lift.eq_of_comp_eq a.continuous b.continuous he (first n) (Subtype.ext hg)
  exact ⟨g,ContinuousMap.ext fun p => congrArg Subtype.val (congrFun he' p)⟩

end Cover
end Monodromy.Singular.Orbit
