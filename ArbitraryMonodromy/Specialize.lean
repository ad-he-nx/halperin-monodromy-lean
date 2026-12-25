module

public import ArbitraryMonodromy.Tables
public import ArbitraryMonodromy.Comparison

@[expose] public section

/-!
The specialization argument of §2. Instead of retaining a minor and
invoking Cohen–Macaulayness, spread a homogeneous basis through the
given nonzero class. Spanning specializes by the multiplication table.
Comparison degree by degree then forces regularity and independence in
each piece. No regularity or dimension premise on the reductions is needed.
-/

namespace Monodromy.Spread
open MvPolynomial Hilbert Filter Module
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {F : List (MvPolynomial ι k)} {d : ℤ}

lemma nonzero (P : Presentation w (Ideal.ofList F) F) (z : S) (hz : z ∈ F) : z ≠ 0 := by
  obtain ⟨l,r,he⟩ := List.append_of_mem hz
  have hr := RegularTail.of_weak P.regular
  rw [he, RegularTail.append] at hr
  intro e
  have H := hr.2.1 1 (by simp [e])
  rw [joinList, sup_bot_eq] at H
  apply P.proper
  rw [Ideal.eq_top_iff_one, he, Ideal.ofList_append]
  exact Ideal.mem_sup_left H

lemma sorted (P : Presentation w (Ideal.ofList F) F) :
    ∀ᶠ t : Finset k in atTop, Sorted w 1 (F.map (pol t)) := by
  have H : ∀ᶠ t : Finset k in atTop, ∀ x ∈ F, pol t x ≠ 0 :=
    (eventually_all_finite F.finite_toSet).mpr fun x hx => survives (nonzero P x hx)
  filter_upwards [H] with t ht
  have e (x) (hx : x ∈ F) : wt w (pol t x) = wt w x :=
    wt_eq (ht x hx) (homogeneous (P.sorted.homogeneous x hx) t)
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [e x hx]
    exact homogeneous (P.sorted.homogeneous x hx) t
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [e x hx]
    exact P.sorted.lower x hx
  · rw [List.pairwise_map]
    apply P.sorted.order.imp_of_mem
    intro x y hx hy le
    rwa [e x hx, e y hy]

lemma first_jet (g : S) (i : ι) :
    constantCoeff (pderiv i g) = g.coeff (Finsupp.single i 1) := by
  simp [constantCoeff_eq, coeff_pderiv]

lemma jets (P : Presentation w (Ideal.ofList F) F) (t : Finset k)
    (g : MvPolynomial ι (K t)) (hg : g ∈ Ideal.ofList (F.map (pol t))) :
    constantCoeff g = 0 ∧ ∀ i, constantCoeff (pderiv i g) = 0 := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    constructor
    · rw [constantCoeff_eq]
      by_contra hn
      have H := P.sorted.homogeneous a ha
        (mem_support_iff.mp (support t a (mem_support_iff.mpr hn)))
      rw [map_zero] at H
      have := P.sorted.lower a ha
      omega
    · intro i
      rw [first_jet]
      by_contra hn
      exact mem_support_iff.mp (support t a (mem_support_iff.mpr hn))
        (P.minimal a (Ideal.subset_span ha) i)
  | zero => simp
  | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  | smul a x _ hx => simp [smul_eq_mul, hx.1, hx.2]

lemma proper_minimal (P : Presentation w (Ideal.ofList F) F) (t : Finset k) :
    Ideal.ofList (F.map (pol t)) ≠ ⊤ ∧ Minimal (Ideal.ofList (F.map (pol t))) := by
  constructor
  · intro h
    have H := (jets P t 1 ((Ideal.eq_top_iff_one _).mp h)).1
    rw [map_one] at H
    exact one_ne_zero H
  · intro a ha i
    rw [← first_jet]
    exact (jets P t a ha).2 i

variable [Finite ι]

theorem specialize [FiniteDimensional k (S ⧸ Ideal.ofList F)]
    (P : Presentation w (Ideal.ofList F) F) {x : S} (hx : IsWeightedHomogeneous w x d)
    (hn : x ∉ Ideal.ofList F) :
    ∀ᶠ t : Finset k in atTop,
      let L := F.map (pol t)
      let J := Ideal.ofList L
      Presentation w J L ∧ pol t x ∉ J ∧ FiniteDimensional (K t) (MvPolynomial ι (K t) ⧸ J) ∧
      finrank (K t) (MvPolynomial ι (K t) ⧸ J) ≤ finrank k (S ⧸ Ideal.ofList F) ∧
      ∀ a, dim w J a = dim w (Ideal.ofList F) a := by
  obtain ⟨β, _, b, δ, hb, sp, li, j, hj⟩ := basis_through P.span hx hn
  have he : b j - x ∈ Ideal.ofList F := Ideal.Quotient.eq.mp hj
  filter_upwards [spanning (b := b) sp, sorted P, member he, sub (b j) x] with t st sort ht subx
  dsimp only
  let L := F.map (pol t)
  let J := Ideal.ofList L
  have gr : GradedIdeal w J := by
    have := (graded_bot (k := K t) w).join (l := L) (fun z hz => ⟨_, sort.homogeneous z hz⟩)
    simpa only [joinList, sup_bot_eq] using this
  have hm : Matches w F (pol t) := fun z hz =>
    ⟨_, lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (P.sorted.lower z hz),
      P.sorted.homogeneous z hz, homogeneous (P.sorted.homogeneous z hz) t⟩
  have hbt : ∀ i, IsWeightedHomogeneous w ((pol t ∘ b) i) (δ i) :=
    fun i => homogeneous (hb i) t
  have card := grade_card P.graded hb sp li
  have upper : ∀ a, dim w J a ≤ dim w (Ideal.ofList F) a := fun a =>
    (grade_bound gr hbt st a).trans_eq (card a).symm
  obtain ⟨reg, eq⟩ := Hilbert.compare P.positive hm P.regular upper
  obtain ⟨proper, minimal⟩ := proper_minimal P t
  obtain ⟨fin, bound⟩ := finite_span st
  refine ⟨⟨P.positive, proper, minimal, rfl, sort, reg⟩, ?_, fin,
    bound.trans (li.fintype_card_le_finrank), eq⟩
  intro h
  have ne := nonzero_of_grade_card gr hbt st (fun a => (eq a).trans (card a)) j
  rw [subx] at ht
  exact ne ((Ideal.Quotient.eq.mpr ht).trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))

end Monodromy.Spread
