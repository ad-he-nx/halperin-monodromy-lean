module

public import ArbitraryMonodromy.Theorems
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple

@[expose] public section

/-! Products of generalized eigenvectors. Stating this for any bilinear
pairing handles both the multiplication of A and evaluation on A. -/

noncomputable section
namespace Monodromy.Torus
open Module Module.End Transfer
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {D T : End k A}

section
variable {X Y Z : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z]

lemma eigen_product (a : End k X) (b : End k Y) (c : End k Z)
    (m : X →ₗ[k] Y →ₗ[k] Z) (rule : ∀ x y, c (m x y) = m (a x) y + m x (b y))
    {α β : k} {x : X} {y : Y} (hx : x ∈ a.maxGenEigenspace α) (hy : y ∈ b.maxGenEigenspace β) :
    m x y ∈ c.maxGenEigenspace (α+β) := by
  obtain ⟨i,hi⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨j,hj⟩ := (mem_maxGenEigenspace _ _ _).mp hy
  clear hx hy
  induction i generalizing x y j with
  | zero =>
    rw [pow_zero, one_apply_eq_self] at hi
    simp [hi]
  | succ i ih =>
    induction j generalizing y with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hj
      simp [hj]
    | succ j jh =>
      have h₁ := ih (x := (a - α • 1) x) (y := y) (by rwa [pow_succ, mul_apply_eq_comp] at hi) (j+1) hj
      have h₂ := jh (y := (b - β • 1) y) (by rwa [pow_succ, mul_apply_eq_comp] at hj)
      have h := (c.maxGenEigenspace (α+β)).add_mem h₁ h₂
      have eq : m ((a - α • 1) x) y + m x ((b - β • 1) y) =
          (c - (α+β) • 1) (m x y) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub,
          map_smul, rule, LinearMap.add_apply, add_smul]
        abel
      rw [eq, mem_maxGenEigenspace] at h
      obtain ⟨n,hn⟩ := h
      exact (mem_maxGenEigenspace _ _ _).mpr ⟨n+1, by rw [pow_succ, mul_apply_eq_comp,hn]⟩

lemma on_generators [IsAlgClosed k] [FiniteDimensional k X] (a : End k X)
    {p : X → Prop} (mem : ∀ α x, x ∈ a.maxGenEigenspace α → p x)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y)) (x : X) : p x := by
  have hx : x ∈ ⨆ α, a.maxGenEigenspace α := by rw [iSup_maxGenEigenspace_eq_top]; trivial
  exact Submodule.iSup_induction (motive := p) _ hx mem zero add

end

/-- Linear maps which preserve every homogeneous piece and satisfy Leibniz. -/
def tangent (V : ℤ → Submodule k A) : Submodule k (End k A) where
  carrier := {D | (∀ d, ∀ x ∈ V d, D x ∈ V d) ∧ (∀ x y, D (x*y) = D x*y + x*D y)}
  zero_mem' := ⟨fun d x _ => (V d).zero_mem, fun x y => by simp⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨fun d x hx => (V d).add_mem (hf.1 d x hx) (hg.1 d x hx), ?_⟩
    intro x y
    simp only [LinearMap.add_apply, hf.2, hg.2, add_mul, mul_add]
    abel
  smul_mem' := by
    intro r f hf
    refine ⟨fun d x hx => (V d).smul_mem _ (hf.1 d x hx), ?_⟩
    intro x y
    simp only [LinearMap.smul_apply, hf.2, smul_add, smul_mul_assoc, mul_smul_comm]

lemma vanish [CharZero k] (H : WeightedCI V) (hD : D ∈ tangent V) (hn : IsNilpotent D) :
    D = 0 := by
  let d : Derivation k A A := Derivation.mk' D (by
    intro x y
    rw [hD.2, smul_eq_mul, smul_eq_mul]
    ring)
  have he : d = 0 := H.nilpotent (.inl inferInstance) hn
    (fun i x hx => by rw [sub_zero]; exact hD.1 i x hx)
  exact congrArg Derivation.toLinearMap he

lemma polynomial_preserves (hD : D ∈ tangent V) {f : End k A}
    (hf : f ∈ Algebra.adjoin k {D}) (d : ℤ) : ∀ x ∈ V d, f x ∈ V d := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain rfl : g = D := hg
    exact hD.1 d
  | algebraMap a => exact fun x hx => (V d).smul_mem a hx
  | add g h _ _ hg hh => exact fun x hx => (V d).add_mem (hg x hx) (hh x hx)
  | mul g h _ _ hg hh => exact fun x hx => hg _ (hh x hx)

end Monodromy.Torus
