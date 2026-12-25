module

public import ArbitraryMonodromy.DescendOrbitDescent

@[expose] public section

/-! Injectivity for the orbit map. Average a primitive upstairs and
descend it on small simplices. The difference downstairs is exact by
barycentric subdivision. -/

noncomputable section
namespace Monodromy.Singular.Orbit
open Scalar Convexity
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

abbrev value (x : Z k X n) : co k X n := x.val

lemma small_zero {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (cov : U ∪ V = Set.univ) (z : Z k X n) (su : Vanish U (value z))
    (sv : Vanish V (value z)) : cls z = 0 := by
  cases n with
  | zero =>
    have e : z = 0 := by
      apply Subtype.ext
      funext σ
      have m : σ (first 0) ∈ U ∪ V := by rw [cov]; trivial
      have c : Set.range σ ⊆ {σ (first 0)} := by
        rintro _ ⟨p,rfl⟩
        exact congrArg σ ((inferInstance : Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _)
      rcases m with a|b
      · exact su σ (c.trans (Set.singleton_subset_iff.mpr a))
      · exact sv σ (c.trans (Set.singleton_subset_iff.mpr b))
    rw [e,map_zero]
  | succ n =>
    obtain ⟨y,e,_⟩ := su.small sv z.property hu hv cov
    exact (Scalar.zero_iff z).mpr ⟨y,e⟩

lemma relative_cycle {U : Set X} (acyc : ∀ m : ℕ, Subsingleton (H k U (m+1)))
    (x : H k X n) : ∃ z : Z k X n, cls z = x ∧ (n ≠ 0 → Vanish U (value z)) := by
  cases n with
  | zero =>
    obtain ⟨z,rfl⟩ := (D k X).onto _ (L k X) x
    exact ⟨z,rfl,fun hn => (hn rfl).elim⟩
  | succ n =>
    obtain ⟨z,e,hz⟩ := Scalar.relative (U := U) x ((acyc n).elim _ _)
    exact ⟨z,e,fun _ => Scalar.restrict_zero hz⟩

lemma relative_any {U : Set X} (acyc : ∀ m : ℕ, Subsingleton (H k U (m+1)))
    (x : co k X n) (dx : Vanish U (d x)) :
    ∃ z : co k X n, d z = d x ∧ (n ≠ 0 → Vanish U z) := by
  cases n with
  | zero => exact ⟨x,rfl,fun hn => (hn rfl).elim⟩
  | succ n =>
    obtain ⟨z,e,hz⟩ := Orbit.relative x dx (acyc n)
    exact ⟨z,e,fun _ => hz⟩

namespace Cover
variable (h : Cover k G π A B)
include h

omit [ContinuousConstSMul G X] in
lemma injective_zero : Function.Injective (mapH k π 0) := by
  intro x y he
  obtain ⟨a,rfl⟩ := (D k Y).onto 0 (L k Y) x
  obtain ⟨b,rfl⟩ := (D k Y).onto 0 (L k Y) y
  have e : Scalar.pull π a = Scalar.pull π b := (D k X).zero_injective _ he
  apply congrArg ((D k Y).toH _ _)
  apply Subtype.ext
  funext σ
  obtain ⟨u,hu⟩ := h.onto (σ (first 0))
  have hs : σ = π.comp (ContinuousMap.const _ u) :=
    ContinuousMap.ext fun p => (congrArg σ ((inferInstance :
      Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _)).trans hu.symm
  rw [hs]
  exact congrArg (fun c : Z k X 0 => value c (ContinuousMap.const _ u)) e

variable [CharZero k] [Fintype G]

lemma primitive (y : co k Y (n+1)) (hy : Vanish B y)
    (x : co k X n) (hx : d x = res π y) :
    ∃ w : co k Y n, Vanish A (y - d w) ∧ Vanish B (y - d w) := by
  have hs : Vanish (π ⁻¹' B) (d x) := by
    rw [hx]
    exact fun σ hs => hy _ ((inside _ π B).mpr hs)
  obtain ⟨z,dz,hz⟩ := relative_any h.up x hs
  have e : d (average G z) = res π y := by rw [average_d,dz,hx,average_res h]
  obtain ⟨w,dw,hw⟩ := h.descent (average_invariant G z)
    (by rw [e,←hx]; exact hs) (fun hn => average_vanish h (hz hn))
  exact ⟨w,h.descend_diff hw y e,fun σ hr => sub_eq_zero.mpr ((hy σ hr).trans (dw σ hr).symm)⟩

theorem injective (n : ℕ) : Function.Injective (mapH k π n) := by
  cases n with
  | zero => exact h.injective_zero
  | succ n =>
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    obtain ⟨y,rfl,hy⟩ := relative_cycle h.down z
    obtain ⟨x,hx⟩ := (Scalar.zero_iff (Scalar.pull π y)).mp hz
    obtain ⟨w,ha,hb⟩ := h.primitive (value y) (hy (Nat.succ_ne_zero _)) x hx
    have hc : d (value y - d w) = 0 := by
      rw [map_sub,show d (value y) = 0 from y.property,dd,sub_self]
    obtain ⟨v,hv,_⟩ := ha.small hb hc h.first_open h.second_open h.cover
    exact (Scalar.zero_iff y).mpr ⟨v+w,by rw [map_add,hv,sub_add_cancel]⟩

end Cover
end Monodromy.Singular.Orbit
