module

public import ArbitraryMonodromy.FilteredClosedGenerators
public import ArbitraryMonodromy.SingularGeneratorType
public import ArbitraryMonodromy.DescendSphereModel

@[expose] public section

/-! The canonical minimal model of a product of truncated polynomial
algebras. A variable of even degree d and truncation exponent p
contributes one generator in degree d and one in degree pd−1. -/

noncomputable section
namespace Monodromy.PL.Closed
open Singular Singular.Fib MvPolynomial
variable {ι : Type} {w p : ι → ℕ} {Y : Type} [TopologicalSpace Y]

def relationDegrees (w p : ι → ℕ) (l : List ι) := l.map fun a => p a * w a - 1

lemma powers_degrees (pos : ∀ a, 0 < w a) (even : ∀ a, Even (w a))
    (size : ∀ a, 1 < p a) (l : List ι) : Equations w (Powers.equations ℚ p l) := by
  intro f hf
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
  have hp := Nat.mul_pos (Nat.zero_lt_of_lt (size a)) (pos a)
  refine ⟨p a * w a - 1,?_,?_⟩
  · obtain ⟨r,hr⟩ := (even a).mul_left (p a)
    exact ⟨r-1,by omega⟩
  rw [Nat.sub_add_cancel hp]
  simpa only [smul_eq_mul] using (isWeightedHomogeneous_X ℚ w a).pow (p a)

lemma degrees_identify {l : List ι} {ns : List ℕ}
    (h : Degrees w (Powers.equations ℚ p l) ns) : ns = relationDegrees w p l := by
  induction l generalizing ns with
  | nil => cases h; rfl
  | cons a l ih =>
    cases h with
    | @cons _ n _ ns hn rest =>
      have hd : IsWeightedHomogeneous w ((X a : MvPolynomial ι ℚ) ^ p a) (n+1) := hn.2.2
      have hw : Finsupp.weight w (Finsupp.single a (p a)) = n+1 :=
        hd (by classical simp [X_pow_eq_monomial,coeff_monomial])
      rw [Finsupp.weight_single,smul_eq_mul] at hw
      exact congrArg₂ List.cons (show n = p a * w a - 1 by omega) (ih rest)

variable [Fintype ι] [SimplyConnectedSpace Y] {R : Type} [CommRing R] [Algebra ℚ R]

theorem power_distribution (M : Model ℚ Y R)
    (grade : GradedIso M.grade (piece (weights w) (Powers.ideal ℚ p)))
    (pos : ∀ a, 0 < w a) (even : ∀ a, Even (w a)) (size : ∀ a, 1 < p a) :
    Distribution (rationalForms Y) w (relationDegrees w p Finset.univ.toList) := by
  let l := (Finset.univ : Finset ι).toList
  have he := Powers.ideal_eq ℚ p (l := l) (by simp [l])
  have g : GradedIso M.grade (piece (weights w) (Ideal.ofList (Powers.equations ℚ p l))) :=
    he.symm ▸ grade
  obtain ⟨B,f,b,T,hf,hb,_⟩ := geometric M g even pos (powers_degrees pos even size l)
    (Powers.regular ℚ p (Finset.nodup_toList _))
  have mn : Monodromy.Minimal (Ideal.ofList (Powers.equations ℚ p l)) := by
    rw [he]
    exact Powers.minimal ℚ size
  obtain ⟨ns,hns,hd⟩ := T.canonical_counts hf b hb (rational_connected Y) pos mn
  rwa [degrees_identify hns] at hd

lemma unit_multiplicity (d p i : ℕ) :
    multiplicity (fun _ : Unit => d) [p*d-1] i =
      (if d = i then 1 else 0) + if p*d-1 = i then 1 else 0 := by
  classical
  simp only [multiplicity,List.count_cons,List.count_nil,zero_add,beq_iff_eq]
  by_cases h : d = i
  · subst d
    simp
  have : IsEmpty {a : Unit // d=i} := ⟨fun a => h a.property⟩
  simp [h]

end Monodromy.PL.Closed
