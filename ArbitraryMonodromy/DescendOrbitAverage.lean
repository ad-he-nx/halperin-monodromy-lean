module

public import ArbitraryMonodromy.DescendOrbitRelative

@[expose] public section

/-! Averaging over a finite group turns an invariant cohomology class
into an invariant cocycle and preserves relative support. -/

noncomputable section
namespace Monodromy.Singular.Orbit
open Scalar
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

def Invariant (G : Type z) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (x : co k X n) := ∀ g : G, res (action g) x = x

variable (G) [Fintype G]

def average (x : co k X n) : co k X n :=
  (Fintype.card G : k)⁻¹ • ∑ g : G, res (action g) x

lemma average_d (x : co k X n) : d (average G x) = average G (d x) := by
  simp only [average,map_smul,map_sum,Scalar.d_res]

lemma average_invariant (x : co k X n) : Invariant G (average G x) := by
  intro g
  rw [average,map_smul,map_sum]
  apply congrArg ((Fintype.card G : k)⁻¹ • ·)
  apply Fintype.sum_equiv (Equiv.mulRight g)
  intro h
  rw [res_comp]
  have he : (action h).comp (action g) = (action (X := X) (h*g)) :=
    ContinuousMap.ext fun x => (mul_smul h g x).symm
  rw [he]
  rfl

variable {G}

lemma average_vanish (h : Cover k G π A B) {x : co k X n}
    (hx : Vanish (π ⁻¹' B) x) : Vanish (π ⁻¹' B) (average G x) := by
  intro σ hs
  let e : co k X n →ₗ[k] k := LinearMap.proj σ
  change e (average G x) = 0
  rw [average,map_smul,map_sum]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro g _
  apply hx ((action g).comp σ)
  rintro _ ⟨p,rfl⟩
  change π (g • σ p) ∈ B
  rw [h.translate]
  exact hs ⟨p,rfl⟩

variable [CharZero k]

lemma average_fixed {x : co k X n} (hx : Invariant G x) : average G x = x := by
  unfold average
  simp_rw [show ∀ g : G, res (action g) x = x from hx]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma average_res (h : Cover k G π A B) (x : co k Y n) :
    average G (res π x) = res π x :=
  average_fixed (fun g => by rw [res_comp,h.comp_action])

omit [CharZero k] in
lemma average_cycle (G : Type z) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [Fintype G] (x : Z k X n) : d (average G x.val) = 0 := by
  let v : co k X n := x.val
  change d (average G v) = 0
  rw [average_d,show d v = 0 from x.property]
  simp [average]

def mean (G : Type z) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [Fintype G] (x : Z k X n) : Z k X n := ⟨average G x.val,average_cycle G x⟩

omit [CharZero k] in
lemma mean_eq (G : Type z) [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [Fintype G] (x : Z k X n) :
    mean G x = (Fintype.card G : k)⁻¹ • ∑ g : G, Scalar.pull (action g) x := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower,Submodule.coe_sum]
  rfl

lemma average_class {x : Z k X n} (hx : ∀ g : G, mapH k (action g) n (cls x) = cls x) :
    cls (mean G x) = cls x := by
  rw [mean_eq,map_smul,map_sum]
  simp_rw [← pull_cls,hx]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end Monodromy.Singular.Orbit
