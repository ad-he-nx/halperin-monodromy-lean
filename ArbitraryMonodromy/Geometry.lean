module

public import ArbitraryMonodromy.Coordinates
public import ArbitraryMonodromy.Presentation

@[expose] public section

/-!
Geometric inputs sufficient for the two algebraic assertions. Integrality
is detected in branch coordinates. The gradient spanning hypothesis is over
the reduced algebra U, with no restriction on the coefficients.
-/

namespace Monodromy
open MvPolynomial
universe u
variable {ι : Type*} {k T U : Type u} [Field k] [CommRing T] [CommRing U]
local notation "S" => MvPolynomial ι k
variable {J : Ideal (MvPolynomial ι k)} {h b : MvPolynomial ι k} {C : Chart J h T U}
    {m r p : ℕ} {a : Fin m → MvPolynomial ι k} {f : Fin r → MvPolynomial ι k}
    {G G' : Set (MvPolynomial ι k)} {F : List (MvPolynomial ι k)} {w : ι → ℤ}

namespace Chart

/-- The valuative test used on the normalization. Varying over all compatible
coordinates avoids choosing one specific model of each fraction field. -/
def Detects (C : Chart J h T U) (f : Fin r → S) (p : ℕ) : Prop :=
  ∀ z, (∀ (V K : Type u) [CommRing V] [Algebra k V] [IsLocalRing V] [Field K]
      (B : Coordinates C f p V K), ∃ x, B.res z = B.incl x) →
    (C.φ.comp (algebraMap C.R T)).IsIntegralElem z

variable [Fintype ι] [CharP k p]

lemma Detects.small (hp : 1 < p) (test : C.Detects f p)
    (ha : ∀ j, a j ∈ J.radical) (hb : b ∈ (cut J h).radical)
    (c : Terms m r → T) (eq : ∑ i, C.φ (c i) • gradient C (rows h a f i) = gradient C b)
    (j : Fin r) : Small C.R (C.ψ h) C.φ (c (some (.inr j))) := by
  let y := C.φ (c (some (.inr j)))
  obtain ⟨d, hd⟩ := (C.unit.map C.φ).exists_right_inv
  have he : y ^ p = C.φ (C.ψ h) * (d * y ^ p) := by rw [← mul_assoc, hd, one_mul]
  refine ⟨p, _, by omega, he, test _ ?_⟩
  intro V K _ _ _ _ B
  have hc := B.valuation ha hb (fun i => C.φ (c i)) eq j
  obtain ⟨z, hz⟩ := Tame.power B.incl B.unit B.parameter hc B.tame.le
  refine ⟨z, ((C.unit.map C.φ).map B.res).mul_right_inj.mp ?_⟩
  rw [← map_mul, ← he, map_pow, ← B.compat]
  exact hz

/-- Pass from spanning by the parameter and conormal rows to an identity
with eventually divisible lifts. -/
theorem Detects.relation (hp : 1 < p) (test : C.Detects f p)
    (surj : Function.Surjective C.φ) (ha : ∀ j, a j ∈ G) (rad : G ⊆ J.radical)
    (hb : b ∈ (cut J h).radical)
    (span : C.gradient b ∈ Submodule.span U (Set.range fun i => C.gradient (rows h a f i))) :
    C.Relation G b := by
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun U).mp span
  choose d hd using fun j => surj (c j)
  have he : ∑ i, C.φ (d i) • gradient C (rows h a f i) = gradient C b := by
    simpa only [hd] using eq
  let e := (Fintype.equivFin (Terms m r)).symm
  refine ⟨_, fun i => rows h a f (e i), fun i => d (e i), ?_, ?_⟩
  · intro i
    dsimp only
    cases e i with
    | none => exact Or.inl rfl
    | some q =>
      cases q with
      | inl l => exact Or.inr (Or.inl (ha l))
      | inr j => exact Or.inr (Or.inr (test.small hp (fun l => rad (ha l)) hb d he j))
  · intro i
    have H := congrFun he.symm i
    rw [← e.sum_comp (fun j => C.φ (d j) • gradient C (rows h a f j))] at H
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gradient] using H

end Chart

/-- A geometric stage. No Frobenius or divisibility conclusion appears in
the inputs. In an application a enumerates G, and f enumerates the tail. -/
def GeometricStage (p : ℕ) (J : Ideal S) (h : S) (G G' : Set S) : Prop :=
  G ⊆ J.radical ∧ G' ⊆ (cut J h).radical ∧ G'.Finite ∧
  ∃ (T U : Type u) (_ : CommRing T) (_ : CommRing U) (_ : ExpChar T p)
    (C : Chart J h T U) (m r : ℕ) (a : Fin m → S) (f : Fin r → S),
      Function.Surjective C.φ ∧ C.Detects f p ∧ (∀ j, a j ∈ G) ∧
      ∀ b ∈ G', C.gradient b ∈ Submodule.span U
        (Set.range fun i => C.gradient (Chart.rows h a f i))

variable [Fintype ι] [CharP k p]

theorem localRows_of_geometry (hp : 1 < p) {tests : List S → Set S}
    (stages : ∀ l h r, F = l ++ h :: r →
      GeometricStage p (Ideal.ofList l) h (tests l) (tests (l ++ [h]))) :
    LocalRows p F tests := by
  intro l h r eq
  obtain ⟨rad, newrad, fin, T, U, _, _, ec, C, _, _, a, f, surj, test, ha, span⟩ :=
    stages l h r eq
  exact ⟨T, U, _, _, ec, C, fin, fun b hb => test.relation hp surj ha rad (newrad hb) (span b hb)⟩

end Monodromy
