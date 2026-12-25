module

public import ArbitraryMonodromy.Free
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

/-! Every prefix quotient is free over its remaining parameters with
the same rank as the final quotient. The coefficient ring of the next
step is the polynomial ring in h over the ring of the shorter tail. -/

namespace Monodromy.Parameters
open MvPolynomial Hilbert Module
universe u v z
variable {ι : Type u} {k : Type v} [Field k] {β : Type z} [Fintype β]
local notation "S" => MvPolynomial ι k
variable {R : Type v} [CommRing R] {w : ι → ℤ}
    {I J : Ideal (MvPolynomial ι k)} {h : MvPolynomial ι k}
    {l r F : List (MvPolynomial ι k)} {b : β → MvPolynomial ι k}

/-- Coordinate partials for an iterated polynomial ring. We use absolute
derivations with explicit behavior on the ground field, so no algebra tower
has to be chosen when adjoining a new parameter. -/
def Partials (r : List S) (p : R →+* S) : Prop :=
  ∀ j : Fin r.length, ∃ D : Derivation ℤ R R,
    (∀ x : k, ∃ a : R, p a = C x ∧ D a = 0) ∧
    ∀ i : Fin r.length, ∃ a : R, p a = r.get i ∧ D a = if i = j then 1 else 0

structure Parametrized (w : ι → ℤ) (J : Ideal S) (r : List S)
    (b : β → S) (p : R →+* S) : Prop where
  free : Free J p b
  graded : Graded w p
  constants : ∃ f : k →+* R, ∀ x, p (f x) = C x
  contains : ∀ a ∈ r, ∃ x, p x = a
  generated : ∀ x, p x ∈ Algebra.adjoin k {a | a ∈ r}
  partials : Partials r p

lemma Parametrized.extend {p : R →+* S} (A : Parametrized w (cut J h) r b p)
    (hw : ∀ i, 0 < w i) (gr : GradedIdeal w J) (hb : Homogeneous w b)
    {e : ℤ} (he : 0 < e) (hh : IsWeightedHomogeneous w h e) (reg : RegularMod J h) :
    Parametrized w J (h :: r) b (adjoin p h) := by
  refine ⟨A.free.extend hw gr A.graded hb he hh reg, A.graded.extend hh, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := A.constants
    exact ⟨Polynomial.C.comp f, fun x => (adjoin_C p h (f x)).trans (hf x)⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Polynomial.X, adjoin_X _ _⟩
    obtain ⟨x, hx⟩ := A.contains a ha
    exact ⟨Polynomial.C x, (adjoin_C _ _ _).trans hx⟩
  · let T := Algebra.adjoin k {a | a ∈ h :: r}
    have hh' : h ∈ T := Algebra.subset_adjoin (List.mem_cons_self ..)
    have sub : Algebra.adjoin k {a | a ∈ r} ≤ T :=
      Algebra.adjoin_mono (fun _ hx => List.mem_cons_of_mem _ hx)
    intro x
    induction x using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact T.add_mem hf hg
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, adjoin_C, map_pow, adjoin_X]
      exact T.mul_mem (sub (A.generated a)) (T.pow_mem hh' _)
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine ⟨Polynomial.derivative'.restrictScalars ℤ, ?_, ?_⟩
      · intro x
        obtain ⟨f, hf⟩ := A.constants
        exact ⟨Polynomial.C (f x), (adjoin_C _ _ _).trans (hf x), Polynomial.derivative_C⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨Polynomial.X, adjoin_X _ _, by simp⟩
        · obtain ⟨x, hx⟩ := A.contains _ (r.get_mem i)
          exact ⟨Polynomial.C x, (adjoin_C _ _ _).trans hx, by simp⟩
    · obtain ⟨D, dc, dv⟩ := A.partials j
      let : Differential R := ⟨D⟩
      refine ⟨Differential.mapCoeffs, ?_, ?_⟩
      · intro x
        obtain ⟨a, ha, da⟩ := dc x
        refine ⟨Polynomial.C a, (adjoin_C _ _ _).trans ha, ?_⟩
        refine (Differential.mapCoeffs_C a).trans ?_
        exact (congrArg Polynomial.C da).trans (map_zero _)
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact ⟨Polynomial.X, adjoin_X _ _,
            (Differential.mapCoeffs_X (A := R)).trans (ite_eq_right (Fin.succ_ne_zero j).symm).symm⟩
        obtain ⟨x, hx, dx⟩ := dv i
        refine ⟨Polynomial.C x, (adjoin_C _ _ _).trans hx, ?_⟩
        refine (Differential.mapCoeffs_C x).trans ?_
        change Polynomial.C (D x) = _
        simp [dx, apply_ite Polynomial.C]

lemma build (hw : ∀ i, 0 < w i) (gr : GradedIdeal w J)
    (deg : ∀ h ∈ r, ∃ e : ℤ, 0 < e ∧ IsWeightedHomogeneous w h e)
    (reg : RegularTail J r) (hb : Homogeneous w b) (init : Free (joinList J r) C b) :
    ∃ (R : Type v) (_ : CommRing R) (_ : IsDomain R) (p : R →+* S), Parametrized w J r b p := by
  induction r generalizing J with
  | nil =>
    rw [join_nil] at init
    exact ⟨k, _, inferInstance, C, init, constants _ _, ⟨RingHom.id _, fun _ => rfl⟩,
      by simp, fun x => Subalgebra.algebraMap_mem _ x, fun j => Fin.elim0 j⟩
  | cons h r ih =>
    obtain ⟨e, he, hh⟩ := deg h (by simp)
    rw [join_cons] at init
    obtain ⟨R, _, _, p, A⟩ := ih (gr.cut hh) (fun a ha => deg _ (List.mem_cons_of_mem _ ha))
      reg.2 init
    exact ⟨Polynomial R, _, inferInstance, adjoin p h, A.extend hw gr hb he hh reg.1⟩

/-- The basis is chosen just once, independently of the prefix. -/
theorem prefixes [FiniteDimensional k (S ⧸ I)] (P : Presentation w I F) :
    ∃ (β : Type (max u v)) (_ : Fintype β) (b : β → S),
      Fintype.card β = finrank k (S ⧸ I) ∧ ∀ l h r, F = l ++ h :: r →
      ∃ (R : Type v) (_ : CommRing R) (_ : IsDomain R) (p : R →+* S),
        Parametrized w (cut (Ideal.ofList l) h) r b p ∧
        Parametrized w (Ideal.ofList l) (h :: r) b (adjoin p h) := by
  obtain ⟨β, _, b, δ, hb, sp, li, _⟩ :=
    basis_through P.span (isWeightedHomogeneous_one k w)
      (fun he => P.proper ((Ideal.eq_top_iff_one _).mpr he))
  have card := finrank_span_eq_card li
  rw [sp, finrank_top] at card
  refine ⟨β, _, b, card.symm, ?_⟩
  intro l h r e
  have rg := RegularTail.of_weak P.regular
  rw [e, RegularTail.append, joinList, sup_bot_eq] at rg
  have gr : GradedIdeal w (Ideal.ofList l) := by
    have H := (graded_bot (k := k) w).join (l := l)
      (fun a ha => ⟨_, P.sorted.homogeneous a (by simp [e, ha])⟩)
    simpa [joinList] using H
  have init : Free (joinList (cut (Ideal.ofList l) h) r) C b := by
    rw [← join_cons, joinList, sup_comm, ← Ideal.ofList_append, ← e, P.ideal]
    exact free_constants sp li
  have H (a) (ha : a ∈ F) : ∃ t : ℤ, 0 < t ∧ IsWeightedHomogeneous w a t :=
    ⟨_, lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (P.sorted.lower a ha), P.sorted.homogeneous a ha⟩
  obtain ⟨_, he, hh⟩ := H h (by simp [e])
  have hom : Homogeneous w b := fun i => ⟨_, hb i⟩
  obtain ⟨R, _, dom, p, A⟩ := build P.positive (gr.cut hh) (r := r)
    (fun a ha => H _ (by simp [e, ha])) rg.2.2 hom init
  exact ⟨R, _, dom, p, A, A.extend P.positive gr hom he hh rg.2.1⟩

end Monodromy.Parameters
