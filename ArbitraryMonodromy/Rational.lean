module

public import ArbitraryMonodromy.Models

@[expose] public section

/-!
A second route to the rational splitting, by specialization. It uses no
algebraic group structure theorem. Monodromy is allowed to be infinite,
and no weight basis for its action is an input.
-/

noncomputable section
namespace Monodromy.Spread
open MvPolynomial Module Transfer Hilbert Filter
universe u v z r
variable {ι : Type u} {k : Type v} [Field k] {β : Type z} [Fintype β]
local notation "S" => MvPolynomial ι k
variable {F : List (MvPolynomial ι k)} {b : β → MvPolynomial ι k}

lemma coordinates (x : S) (c : β → k)
    (hc : ∑ j, c j • family (Ideal.ofList F) b j = Ideal.Quotient.mk (Ideal.ofList F) x) :
    ∀ᶠ t : Finset k in atTop, ∑ j, scalar t (c j) • family (idealAt F t) (pol t ∘ b) j =
      Ideal.Quotient.mk (idealAt F t) (pol t x) := by
  let g := fun j => C (c j) * b j
  have H : (∑ j, g j) - x ∈ Ideal.ofList F := by
    apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mkₐ k (Ideal.ofList F) _ = _
    have e (j) : g j = c j • b j := by rw [Algebra.smul_def]; rfl
    simp only [map_sum, e, map_smul]
    exact hc
  filter_upwards [member H, sub (∑ j, g j) x, sum Finset.univ g,
    eventually_all.mpr (fun j => mul (C (c j)) (b j)),
    eventually_all.mpr (fun j => pol_const (ι := ι) (c j))] with t ht he hs hm ht'
  rw [he, hs] at ht
  rw [← Ideal.Quotient.eq.mpr ht, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [hm, ht']
  have e : C (scalar t (c j)) * pol t (b j) = scalar t (c j) • pol t (b j) := by
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact (map_smul (Ideal.Quotient.mkₐ (K t) (idealAt F t)) (scalar t (c j)) (pol t (b j))).symm

variable {τ : Type r} {l : Filter τ} {σ : τ → Finset k}

def along (hσ : Tendsto σ l atTop) : Scalars k l (fun i => K (σ i)) where
  send i := scalar (σ i)
  zero i := (scalars k).zero (σ i)
  one i := (scalars k).one (σ i)
  add a b := hσ.eventually ((scalars k).add a b)
  mul a b := hσ.eventually ((scalars k).mul a b)

lemma red_mk (hσ : Tendsto σ l atTop)
    (M : Frame (along hσ) (S ⧸ Ideal.ofList F) (fun i => fibre F (σ i)) β)
    (src : ⇑M.src = family (Ideal.ofList F) b)
    (tgt : ∀ i, ⇑(M.tgt i) = family (idealAt F (σ i)) (pol (σ i) ∘ b)) (x : S) :
    ∀ᶠ i in l, M.red i (Ideal.Quotient.mk (Ideal.ofList F) x) =
      Ideal.Quotient.mk (idealAt F (σ i)) (pol (σ i) x) := by
  let y := Ideal.Quotient.mk (Ideal.ofList F) x
  have hc : ∑ j, M.src.repr y j • family (Ideal.ofList F) b j = y := by
    rw [← src]; exact M.src.sum_repr y
  filter_upwards [hσ.eventually (coordinates x _ hc)] with i hi
  rw [Frame.red, Basis.equivFun_symm_apply, tgt i]
  exact hi

lemma red_mul (hσ : Tendsto σ l atTop)
    (M : Frame (along hσ) (S ⧸ Ideal.ofList F) (fun i => fibre F (σ i)) β)
    (src : ⇑M.src = family (Ideal.ofList F) b)
    (tgt : ∀ i, ⇑(M.tgt i) = family (idealAt F (σ i)) (pol (σ i) ∘ b))
    (x y : S ⧸ Ideal.ofList F) :
    ∀ᶠ i in l, M.red i (x * y) = M.red i x * M.red i y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  filter_upwards [red_mk hσ M src tgt x, red_mk hσ M src tgt y, red_mk hσ M src tgt (x*y),
    hσ.eventually (mul x y)] with i hx hy hxy e
  rw [← map_mul, hxy, hx, hy, e, map_mul]

theorem from_models {w : ι → ℤ} {δ : β → ℤ} {s : ℤ}
    (A : Basis β k (S ⧸ Ideal.ofList F)) (src : ⇑A = family (Ideal.ofList F) b)
    (ad : Adapted A δ (piece w (Ideal.ofList F)))
    (data : ∀ᶠ t : Finset k in atTop, Good w F b δ s t) :
    Nonempty (Splitting (piece w (Ideal.ofList F)) s) := by
  let T := {t : Finset k // Good w F b δ s t}
  let σ : T → Finset k := Subtype.val
  let l := comap σ atTop
  have hσ : Tendsto σ l atTop := tendsto_comap
  have : l.NeBot := by
    apply comap_neBot
    intro U hU
    obtain ⟨t, ht, hu⟩ := (data.and (show ∀ᶠ t : Finset k in atTop, t ∈ U from hU)).exists
    exact ⟨⟨t, ht⟩, hu⟩
  choose B tgt ok using fun i : T => i.property.1
  let M : Frame (along hσ) (S ⧸ Ideal.ofList F) (fun i => fibre F (σ i)) β := ⟨A, B⟩
  have C : Compatible M δ (piece w (Ideal.ofList F)) (fun i => piece w (idealAt F (σ i))) :=
    ⟨ad, ok, red_mul hσ M src tgt⟩
  exact transfer M C (fun i => i.property.2)

end Monodromy.Spread

namespace Monodromy
open MvPolynomial Module Transfer Hilbert CategoryTheory
universe u v w z b
variable {ι : Type u} [Fintype ι] {k : Type v} [Field k] [CharZero k]
local notation "S" => MvPolynomial ι k
variable {wt : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}
    [FiniteDimensional k (MvPolynomial ι k ⧸ I)]

/-- A simultaneous left inverse to the defect, equivariant for every graded
algebra automorphism, without choosing an algebraic closure. -/
theorem Presentation.rational_splitting (P : Presentation wt I F)
    (square : F.length = Fintype.card ι) (rows : RowsInFiniteFields.{u,v} wt F.length)
    {s : ℤ} (hs : 0 < s) : Nonempty (Splitting (piece wt I) s) := by
  have e := P.ideal
  subst I
  obtain ⟨β, _, b, δ, hb, sp, li, _⟩ := basis_through P.span (isWeightedHomogeneous_one k wt)
    (fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨A, src, ad⟩ := adapted_basis P.graded hb sp li
  exact Spread.from_models A src ad (Spread.models P square rows hs hb sp li)

/-- Theorem 1 at the level of spectral sequences with given pairings,
conditional on finite-field branch geometry. No hypothesis on the image
of the monodromy group, equivariant splitting, or Hilbert dimensions. -/
theorem rational_collapse {C : Type w} {G : Type z} [Group G]
    {E : Pages.Family.{v,w,b} k C}
    (P : Presentation wt I F) (square : F.length = Fintype.card ι)
    (rows : RowsInFiniteFields.{u,v} wt F.length)
    (act : GradedAction k G (S ⧸ I)) (gr : act.grade = piece wt I)
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E := by
  apply Pages.collapse support pairs
  intro s hs _
  obtain ⟨r⟩ := P.rational_splitting square rows hs
  have R : Splitting act.grade s := gr.symm ▸ r
  exact Splitting.split act R

end Monodromy
