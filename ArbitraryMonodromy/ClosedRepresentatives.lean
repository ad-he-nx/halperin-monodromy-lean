module

public import ArbitraryMonodromy.ClosedRealize
public import ArbitraryMonodromy.ClosedWeights
public import ArbitraryMonodromy.RationalNatural
public import ArbitraryMonodromy.DescendModelEquiv
public import ArbitraryMonodromy.CompleteIntersection

@[expose] public section

/-! Choosing closed polynomial forms representing the generators of singular cohomology. -/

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

def target (n : ℕ) : (rationalForms Y).H n →ₗ[ℚ] S ⧸ I :=
  e.alg.toLinearMap.comp ((M.embed n).comp (rational Y n).toLinearMap)

lemma target_apply (x : (rationalForms Y).H n) :
    target M e n x = e.alg (M.embed n (rational Y n x)) := rfl

lemma target_inj (n : ℕ) : Function.Injective (target M e n) :=
  e.alg.injective.comp ((M.embed_injective n).comp (rational Y n).injective)

lemma target_cup (x : (rationalForms Y).H i) (y : (rationalForms Y).H j) :
    target M e (i+j) ((rationalForms Y).cup _ _ x y) = target M e i x * target M e j y := by
  rw [target_apply,rational_cup,M.embed_cup,map_mul]
  rfl

lemma target_unit : target M e 0 ((rationalForms Y).toH 0
    ⟨(rationalForms Y).unit,(rationalForms Y).closed⟩) = 1 := by
  rw [target_apply,rational_unit,show M.embed 0 (oneH ℚ Y) = 1 from map_one M.algebraEquiv,map_one]

lemma target_homogeneous (x : (rationalForms Y).H n) :
    target M e n x ∈ piece (weights w) I n :=
  (e.mem n _).mpr (show M.embed n (rational Y n x) ∈ (M.embed n).range from ⟨_,rfl⟩)

lemma representative (p : Poly w n) :
    ∃ z, target M e n ((rationalForms Y).toH n z) = Ideal.Quotient.mk I p.val := by
  let r := Ideal.Quotient.mk I p.val
  have hr : r ∈ piece (weights w) I n := mem_piece.mpr ⟨p.val,homogeneous p,rfl⟩
  have hx : e.alg.symm r ∈ M.grade n := (e.mem _ _).mp (by rwa [e.alg.apply_symm_apply])
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (show e.alg.symm r ∈ (M.embed n).range from hx)
  obtain ⟨a,rfl⟩ := (rational Y n).surjective x
  obtain ⟨z,rfl⟩ := (rationalForms Y).onto n a
  exact ⟨z,(congrArg e.alg hx).trans (e.alg.apply_symm_apply r)⟩

def representatives (a : ι) : F (rationalForms Y) (w a) :=
  (representative M e (variableOf w a)).choose

variable (hw : ∀ a, Even (w a))

def polynomialMap := realize (rationalForms Y) hw (representatives M e)

lemma target_X (a : ι) : target M e (w a) (cls (polynomialMap M e hw) _ (variableOf w a)) =
    Ideal.Quotient.mk I (X a) := by
  have h : image (polynomialMap M e hw) _ (variableOf w a) = representatives M e a :=
    Subtype.ext (realize_X _ hw (representatives M e) a)
  exact (congrArg (fun z => target M e _ ((rationalForms Y).toH _ z)) h).trans
    (representative M e (variableOf w a)).choose_spec

end Monodromy.PL.Closed

