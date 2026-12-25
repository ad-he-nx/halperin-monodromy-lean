module

public import ArbitraryMonodromy.Separability

@[expose] public section

/-!
The reduced gradient identity. A cleared separable equation places its
evaluation in the preceding radical. Differentiating that equation modulo
the rows of the base parameters and of the radical generators yields the
required spanning property. This replaces the localized conormal sequence.
-/

noncomputable section
namespace Monodromy.Parameters
open Polynomial
variable {ι k U P : Type*} [Field k] [CommRing U] [CommRing P]
local notation "S" => MvPolynomial ι k
variable {q : MvPolynomial ι k →+* U} {L : Submodule U (ι → U)}

def grad (q : S →+* U) (x : S) : ι → U := fun i => q (MvPolynomial.pderiv i x)

lemma grad_add (q : S →+* U) (x y : S) : grad q (x+y) = grad q x + grad q y := by
  ext i
  simp [grad]

lemma grad_mul (q : S →+* U) (x y : S) :
    grad q (x*y) = q y • grad q x + q x • grad q y := by
  ext i
  simp only [grad, MvPolynomial.pderiv_mul, map_add, map_mul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma grad_adjoin {F : Set S} (gen : ∀ a ∈ F, grad q a ∈ L) {x : S}
    (hx : x ∈ Algebra.adjoin k F) : grad q x ∈ L := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact gen _ ha
  | algebraMap a =>
    have H : grad q (algebraMap k S a) = 0 := by
      ext i
      simp [grad, MvPolynomial.algebraMap_eq]
    rw [H]
    exact L.zero_mem
  | add a b _ _ ha hb => rw [grad_add]; exact L.add_mem ha hb
  | mul a b _ _ ha hb => rw [grad_mul]; exact L.add_mem (L.smul_mem _ ha) (L.smul_mem _ hb)

lemma grad_ideal {G : Set S} (gen : ∀ a ∈ G, grad q a ∈ L)
    (ker : ∀ x ∈ Ideal.span G, q x = 0) {x : S} (hx : x ∈ Ideal.span G) : grad q x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem a ha => exact gen _ ha
  | zero =>
    have H : grad q 0 = 0 := by ext; simp [grad]
    rw [H]
    exact L.zero_mem
  | add a b _ _ ha hb => rw [grad_add]; exact L.add_mem ha hb
  | smul a b hb ih =>
    rw [smul_eq_mul, grad_mul, ker b hb, zero_smul, zero_add]
    exact L.smul_mem _ ih

lemma chain {p : P →+* S} (base : ∀ a, grad q (p a) ∈ L) (x : S) (f : P[X]) :
    grad q (adjoin p x f) - q (adjoin p x (derivative f)) • grad q x ∈ L := by
  induction f using Polynomial.induction_on with
  | C a =>
    rw [adjoin_C, derivative_C, map_zero, map_zero, zero_smul, sub_zero]
    exact base a
  | add f g hf hg =>
    rw [map_add, grad_add, map_add, map_add, map_add, add_smul, add_sub_add_comm]
    exact L.add_mem hf hg
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_mul, adjoin_X,
      map_add, map_mul (adjoin p x) _ X, adjoin_X, map_add, map_mul q, grad_mul]
    convert L.smul_mem (q x) ih using 1
    rw [smul_sub, smul_smul, mul_comm (q x), add_smul]
    abel

variable [IsDomain P] [IsReduced U] [Algebra (FractionRing P) U]
    [FiniteDimensional (FractionRing P) U]

theorem conormal {G : Set S} {p : P →+* S}
    (map : ∀ c, algebraMap (FractionRing P) U (algebraMap P (FractionRing P) c) = q (p c))
    (small : Module.finrank (FractionRing P) U < ringChar (FractionRing P))
    (ker : ∀ a, q a = 0 ↔ a ∈ Ideal.span G)
    (base : ∀ a, grad q (p a) ∈ L) (gen : ∀ a ∈ G, grad q a ∈ L) (x : S) : grad q x ∈ L := by
  obtain ⟨f, hf, unit⟩ := clear_equation P small (q x)
  have e (g : P[X]) : aeval (q x) (g.map (algebraMap P (FractionRing P))) =
      q (adjoin p x g) := by
    rw [aeval_def, eval₂_map]
    have comp : (algebraMap (FractionRing P) U).comp (algebraMap P (FractionRing P)) = q.comp p :=
      RingHom.ext map
    rw [comp, ← hom_eval₂]
    rfl
  rw [e] at hf unit
  have H := grad_ideal gen (fun a ha => (ker a).mpr ha) ((ker _).mp hf)
  have hx := L.sub_mem H (chain base x f)
  rw [sub_sub_cancel] at hx
  obtain ⟨a, ha⟩ := unit.exists_left_inv
  simpa only [smul_smul, ha, one_smul] using L.smul_mem a hx

end Monodromy.Parameters
