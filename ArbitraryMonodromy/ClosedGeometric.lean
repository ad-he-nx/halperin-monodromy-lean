module

public import ArbitraryMonodromy.ClosedRepresentatives
public import ArbitraryMonodromy.ClosedResolution

@[expose] public section

/-! The pure model of a rational complete intersection maps to the actual forms of the space. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

open Singular Singular.Fib
variable {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R] [Algebra ℚ R]
    (M : Model ℚ Y R) {I : Ideal (MvPolynomial ι ℚ)}
    (e : GradedIso M.grade (piece (weights w) I))

variable (hw : ∀ a, Even (w a))

lemma target_C (r : ℚ) (h : IsWeightedHomogeneous w (C r) 0) :
    target M e 0 (cls (polynomialMap M e hw) 0 ⟨C r,h⟩) = Ideal.Quotient.mk I (C r) := by
  have he : (⟨C r,h⟩ : Poly w 0) = r • (⟨1,isWeightedHomogeneous_one ℚ w⟩ : Poly w 0) :=
    Subtype.ext (show C r = r • (1 : S) by rw [Algebra.smul_def,mul_one]; rfl)
  rw [he,map_smul,map_smul,cls_unit,target_unit]
  exact (Algebra.smul_def r (1 : S ⧸ I)).trans (mul_one _)

set_option maxHeartbeats 600000 in
theorem target_cls (p : Poly w n) :
    target M e n (cls (polynomialMap M e hw) n p) = Ideal.Quotient.mk I p.val := by
  refine polynomial_induction w (fun n p h =>
    target M e n (cls (polynomialMap M e hw) n ⟨p,h⟩) = Ideal.Quotient.mk I p)
    (target_C M e hw) (fun a _ => target_X M e hw a) ?_ ?_ ?_ p.val p.property
  · intro n h
    change target M e n (cls (polynomialMap M e hw) _ 0) = _
    rw [map_zero,map_zero,map_zero]
  · intro n a b ha hb ia ib
    change target M e n (cls (polynomialMap M e hw) _ ((⟨a,ha⟩ : Poly w n)+⟨b,hb⟩)) = _
    rw [map_add,map_add,ia,ib,map_add]
  · intro i j a b ha hb ia ib
    change target M e (i+j) (cls (polynomialMap M e hw) _ (product w rfl (⟨a,ha⟩ : Poly w i) (⟨b,hb⟩ : Poly w j))) = _
    rw [cls_prod,target_cup,ia,ib,map_mul]

theorem presented : Presents (polynomialMap M e hw) I where
  onto n x := by
    obtain ⟨p,hp,he⟩ := mem_piece.mp (target_homogeneous M e x)
    refine ⟨⟨p,integral.mpr hp⟩,target_inj M e n ?_⟩
    rw [target_cls]
    exact he
  exact_ideal {n} p := by
    rw [← map_eq_zero_iff (target M e n) (target_inj M e n),target_cls,
      Ideal.Quotient.eq_zero_iff_mem]

variable {L : List (MvPolynomial ι ℚ)}

/-- Start with the even polynomial generators, then adjoin an odd generator
for each relation. The resulting free model maps to rational forms by a
quasi-isomorphism inducing the given presentation on the polynomial part. -/
theorem geometric (e : GradedIso M.grade (piece (weights w) (Ideal.ofList L)))
    (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a)
    (E : Equations w L) (reg : RegularTail ⊥ L) :
    ∃ (B : DGA ℚ) (g : (free hw).Hom B) (b : B.Hom (rationalForms Y)),
      Tower (DGA.Hom.id (free hw)) L g ∧ Presents g (Ideal.ofList L) ∧ b.QuasiIso ∧
        ∀ i (p : Poly w i),
          target M e i (b.mapH i (cls g i p)) = Ideal.Quotient.mk (Ideal.ofList L) p.val := by
  obtain ⟨B,g,T,hg⟩ := resolve hw pos E reg
  obtain ⟨b,hb,h⟩ := T.quasi hg (presented M e hw)
  exact ⟨B,g,b,T,hg,hb,fun _ p => by rw [h,target_cls]⟩

end Monodromy.PL.Closed

