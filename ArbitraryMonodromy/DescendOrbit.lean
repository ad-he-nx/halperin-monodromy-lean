module

public import ArbitraryMonodromy.DescendOrbitInjective

@[expose] public section

/-! Invariant cohomology for finite orbit spaces with an exceptional
neighbourhood. Pullback identifies the full cohomology downstairs with
the fixed classes upstairs, including degree zero. -/

noncomputable section
namespace Monodromy.Singular.Orbit.Cover
open Scalar
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

variable (h : Cover k G π A B)
include h

lemma descend_cycle (x : Z k X n) (fixed : Invariant G (value x))
    (rel : n ≠ 0 → Vanish (π ⁻¹' B) (value x)) :
    cls x ∈ LinearMap.range (mapH k π n) := by
  have dx : d (value x) = 0 := x.property
  obtain ⟨y,hb,hy⟩ := h.descent fixed (by rw [dx];exact fun _ _ => rfl) rel
  have ha : Vanish A (d y) := by
    have e := h.descend_diff hy 0 (by rw [dx,map_zero])
    rw [zero_sub] at e
    exact fun σ hs => neg_eq_zero.mp (e σ hs)
  obtain ⟨v,hv,va,vb⟩ := ha.small hb (dd y) h.first_open h.second_open h.cover
  let z : Z k Y n := ⟨y-v,by change d (y-v) = 0;rw [map_sub,hv,sub_self]⟩
  have e : cls (Scalar.pull π z - x) = 0 := by
    refine small_zero (h.first_open.preimage π.continuous)
      (h.second_open.preimage π.continuous) ?_ _ ?_ ?_
    · rw [← Set.preimage_union,h.cover,Set.preimage_univ]
    · intro σ hs
      change y (π.comp σ) - v (π.comp σ) - value x σ = 0
      rw [va _ ((inside _ π A).mpr hs),sub_zero]
      exact sub_eq_zero.mpr (hy σ (.inl hs))
    · intro σ hs
      change y (π.comp σ) - v (π.comp σ) - value x σ = 0
      rw [vb _ ((inside _ π B).mpr hs),sub_zero]
      exact sub_eq_zero.mpr (hy σ (.inr hs))
  rw [map_sub,sub_eq_zero] at e
  exact ⟨cls z,e⟩

lemma fixed_range (z : H k X n) (hz : z ∈ LinearMap.range (mapH k π n)) (g : G) :
    mapH k (action g) n z = z := by
  obtain ⟨a,rfl⟩ := hz
  change ((induce (ModuleCat.of k k) (action g) n).comp (induce _ π n)) a = _
  rw [← induce_comp,h.comp_action]

theorem invariants [CharZero k] [Finite G] (n : ℕ) :
    Function.Injective (mapH k π n) ∧
      ∀ z, z ∈ LinearMap.range (mapH k π n) ↔ ∀ g : G, mapH k (action g) n z = z := by
  let := Fintype.ofFinite G
  refine ⟨h.injective n,fun z => ⟨h.fixed_range z,?_⟩⟩
  intro hz
  obtain ⟨x,rfl,hx⟩ := relative_cycle h.up z
  have e := h.descend_cycle (mean G x) (average_invariant G (value x))
    (fun hn => average_vanish h (hx hn))
  rwa [average_class hz] at e

end Monodromy.Singular.Orbit.Cover
