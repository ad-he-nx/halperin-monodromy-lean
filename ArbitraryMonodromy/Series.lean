module

public import ArbitraryMonodromy.Exact
public import ArbitraryMonodromy.Differences
public import Mathlib.RingTheory.MvPolynomial.Ideal

@[expose] public section

/-!
Derive the Hilbert series identity by two regular sequences, the equations
and the variables. The latter quotient has dimension one in degree zero
and is zero in every other degree.
-/

noncomputable section
namespace Monodromy.Hilbert
open MvPolynomial Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

lemma variables_ideal (k : Type*) [Field k] (l : List ι) :
    Ideal.ofList (l.map (X (R := k))) = Ideal.span (X '' {i | i ∈ l}) := by
  unfold Ideal.ofList
  congr 1
  ext x
  simp

lemma variables_regular (k : Type*) [Field k] (l : List ι) (nodup : l.Nodup) :
    RegularTail ⊥ (l.map (X (R := k))) := by
  suffices ∀ xs ys, l = xs ++ ys →
      RegularTail (Ideal.ofList (xs.map (X (R := k)))) (ys.map X) by
    simpa using this [] l rfl
  intro xs ys
  induction ys generalizing xs with
  | nil => intro _; trivial
  | cons i ys ih =>
    intro he
    constructor
    · intro z hz
      rw [variables_ideal] at hz ⊢
      apply ((span_X_image_isPrime _).mem_or_mem hz).resolve_left
      intro hi
      obtain ⟨j, hj, hj'⟩ := mem_ideal_span_X_image.mp hi (Finsupp.single i 1)
        (by rw [support_X]; simp)
      rw [he, List.nodup_append] at nodup
      exact hj' (Finsupp.single_eq_of_ne (nodup.2.2 _ hj i (by simp)))
    · have h := ih (xs ++ [i]) (by simp [he])
      simpa only [List.map_append, List.map_singleton, append_eq_cut] using h

def series (w : ι → ℤ) (I : Ideal S) (d : ℤ) : ℤ := dim w I d

lemma below (hw : ∀ i, 0 < w i) (I : Ideal S) : ∀ d < 0, series w I d = 0 := by
  intro d hd
  rw [series, dim, negative hw _ hd, finrank_bot, Nat.cast_zero]

variable [Finite ι]

lemma cut_series (hw : ∀ i, 0 < w i) (gr : GradedIdeal w I)
    {h : S} {d : ℤ} (hh : IsWeightedHomogeneous w h d) (reg : RegularMod I h) :
    series w (cut I h) = diff d (series w I) := by
  funext i
  have H := (regular_iff hw gr hh).mp reg i
  unfold diff series
  omega

lemma presentation_series (hw : ∀ i, 0 < w i) (gr : GradedIdeal w I)
    (hom : ∀ f ∈ F, IsWeightedHomogeneous w f (wt w f)) (reg : RegularTail I F) :
    series w (joinList I F) = steps (F.map (wt w)) (series w I) := by
  induction F generalizing I with
  | nil => simp [steps]
  | cons h F ih =>
    have hh := hom h (by simp)
    rw [join_cons, ih (gr.cut hh) (fun f hf => hom f (List.mem_cons_of_mem _ hf)) reg.2,
      cut_series hw gr hh reg.1, List.map_cons, steps]

lemma at_zero (k : Type*) [Field k] (hw : ∀ i, 0 < w i) :
    series w (⊥ : Ideal (MvPolynomial ι k)) 0 = 1 := by
  rw [series, dim_bot _ hw, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
  have z (x : Monomials w 0) : x.val = 0 := by
    by_contra hn
    have := weight_pos hw hn
    rw [x.property] at this
    exact lt_irrefl _ this
  exact ⟨⟨fun x y => Subtype.ext ((z x).trans (z y).symm)⟩, ⟨⟨0, map_zero _⟩⟩⟩

omit [Finite ι] in
lemma steps_zero {es : List ℤ} {f : ℤ → ℤ}
    (lo : ∀ i < 0, f i = 0) (pos : ∀ e ∈ es, 0 < e) : steps es f 0 = f 0 := by
  induction es generalizing f with
  | nil => rfl
  | cons e es ih =>
    have he := pos e (by simp)
    rw [steps, ih _ (fun a ha => pos a (List.mem_cons_of_mem _ ha)), diff,
      lo (0-e) (by omega), sub_zero]
    intro i hi
    rw [diff, lo i hi, lo (i-e) (by omega), sub_zero]

lemma variables_series (k : Type*) [Field k] (hw : ∀ i, 0 < w i)
    (l : List ι) (nodup : l.Nodup) (all : ∀ i, i ∈ l) :
    steps (l.map w) (series w (⊥ : Ideal (MvPolynomial ι k))) = delta := by
  have ee : wt w ∘ X (R := k) = w := by
    funext i
    exact wt_eq (X_ne_zero _) (isWeightedHomogeneous_X _ _ _)
  have hom : ∀ f ∈ l.map (X (R := k)), IsWeightedHomogeneous w f (wt w f) := by
    intro f hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
    rw [show wt w (X i : MvPolynomial ι k) = w i from congrFun ee i]
    exact isWeightedHomogeneous_X _ _ _
  have E := presentation_series hw (graded_bot _) hom (variables_regular k l nodup)
  rw [List.map_map, ee, joinList, sup_bot_eq] at E
  funext d
  by_cases hd : d = 0
  · subst d
    rw [steps_zero (below hw _), at_zero _ hw]
    · simp [delta]
    · simpa using fun i (_ : i ∈ l) => hw i
  · rw [← E, variables_ideal, series, dim, delta, ite_eq_right hd]
    suffices piece w (Ideal.span (X '' {i | i ∈ l} : Set (MvPolynomial ι k))) d = ⊥ by
      rw [this, finrank_bot, Nat.cast_zero]
    apply bot_unique
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.mp hx
    rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_X_image]
    intro a ha
    have hn : a ≠ 0 := by
      intro e
      exact hd ((hf (mem_support_iff.mp ha)).symm.trans (by rw [e, map_zero]))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hn
    exact ⟨i, all i, hi⟩

end Monodromy.Hilbert
