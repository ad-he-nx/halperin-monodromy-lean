module

public import ArbitraryMonodromy.IntegralSubgroup

@[expose] public section

/-!
Corollary 3, splitting for representations given by regular matrix
coefficients. The field has characteristic zero. The group may be any
subgroup acting on the algebra, including its whole graded automorphism
group. The proof constructs a Reynolds operator directly from good reductions.
-/

noncomputable section
namespace Monodromy
open Module MvPolynomial Hilbert Transfer Filter CategoryTheory
universe u v w z
variable {k : Type u} [Field k] [CharZero k] {G : Type v} [Group G]
    {A : Type w} [CommRing A] [Algebra k A] {ι : Type u} [Fintype ι]
    {β : Type u} [Fintype β]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {F : List (MvPolynomial ι k)} {b : β → MvPolynomial ι k} {δ : β → ℤ}

namespace Spread

def Model (w : ι → ℤ) (F : List S) (b : β → S) (δ : β → ℤ) (t : Finset k) : Prop :=
  (∃ B : Basis β (K t) (fibre F t), ⇑B = family (idealAt F t) (pol t ∘ b) ∧
    Adapted B δ (piece w (idealAt F t))) ∧ Presentation w (idealAt F t) (F.map (pol t)) ∧
    finrank (K t) (fibre F t) < prime t

theorem has_models [FiniteDimensional k (S ⧸ Ideal.ofList F)]
    (P : Presentation w (Ideal.ofList F) F)
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (δ i))
    (sp : Submodule.span k (Set.range (family (Ideal.ofList F) b)) = ⊤)
    (li : LinearIndependent k (family (Ideal.ofList F) b)) :
    ∀ᶠ t : Finset k in atTop, Model w F b δ t := by
  have hn : (1 : S) ∉ Ideal.ofList F := fun h => P.proper ((Ideal.eq_top_iff_one _).mpr h)
  filter_upwards [specialize P (isWeightedHomogeneous_one k w) hn, spanning (b := b) sp,
    large (k := k) (finrank k (S ⧸ Ideal.ofList F))] with t data st big
  obtain ⟨P', _, _, bound, eq⟩ := data
  have hbt : ∀ i, IsWeightedHomogeneous w ((pol t ∘ b) i) (δ i) :=
    fun i => homogeneous (hb i) t
  have card := grade_card P.graded hb sp li
  have lit := independent P'.graded hbt st (fun d => (eq d).trans (card d))
  exact ⟨adapted_basis P'.graded hbt st lit, P', bound.trans_lt big⟩

omit [CharZero k] in
theorem reynolds_of_models (P : GradedAction k G A)
    (e : GradedIso P.grade (piece w (Ideal.ofList F))) (square : F.length = Fintype.card ι)
    (D : Basis β k (S ⧸ Ideal.ofList F)) (src : ⇑D = family (Ideal.ofList F) b)
    (ad : Adapted D δ (piece w (Ideal.ofList F)))
    (data : ∀ᶠ t : Finset k in atTop, Model w F b δ t) : Nonempty (Reynolds P) := by
  let T := {t : Finset k // Model w F b δ t}
  let σ : T → Finset k := Subtype.val
  let l := comap σ atTop
  have hσ : Tendsto σ l atTop := tendsto_comap
  have : l.NeBot := by
    apply comap_neBot
    intro U hU
    obtain ⟨t, ht, hu⟩ := (data.and (show ∀ᶠ t : Finset k in atTop, t ∈ U from hU)).exists
    exact ⟨⟨t, ht⟩, hu⟩
  choose B tgt ok using fun i : T => i.property.1
  let L := e.alg.symm.toLinearEquiv
  let M₀ : Frame (along hσ) (S ⧸ Ideal.ofList F) (fun i => fibre F (σ i)) β := ⟨D,B⟩
  let M : Frame (along hσ) A (fun i => fibre F (σ i)) β := ⟨D.map L,B⟩
  let W := fun i : T => piece w (idealAt F (σ i))
  have C : Compatible M δ P.grade W := by
    refine ⟨fun d => ?_, ok, fun x y => ?_⟩
    · have eq : P.grade d = (piece w (Ideal.ofList F) d).map L.toLinearMap := by
        ext x
        constructor
        · exact fun hx => ⟨e.alg x,(e.mem d x).mpr hx,e.alg.symm_apply_apply _⟩
        · rintro ⟨y,hy,rfl⟩
          exact (e.symm.mem _ _).mpr hy
      rw [eq, ad d, Submodule.map_span, ← Set.range_comp]
      rfl
    · have h := red_mul hσ M₀ src tgt (e.alg x) (e.alg y)
      rw [← map_mul] at h
      exact h
  apply sample_reynolds P M W C
  intro t
  let Q := specialized P M W t
  have P' : Presentation w (idealAt F (σ t)) (F.map (pol (σ t))) := t.property.2.1
  have dim : finrank (K (σ t)) (fibre F (σ t)) < prime (σ t) := t.property.2.2
  have : Nontrivial (fibre F (σ t)) := Ideal.Quotient.nontrivial_iff.mpr P'.proper
  have := Module.Finite.of_basis (M.tgt t)
  have := Q.finite_image
  apply Q.image_order (prime (σ t)) dim (P'.dimension_duality (by simp [square]))
  intro D nil hD
  exact P'.nilpotent _ (Fact.out : (prime (σ t)).Prime).one_lt (branch_input _ _ dim) nil hD

end Spread

theorem GradedAction.reynolds (P : GradedAction k G A) (H : WeightedCI P.grade) :
    Nonempty (Reynolds P) := by
  obtain ⟨ι,_,wt,I,F,P',square,⟨e⟩⟩ := H.minimize
  have := H.finite
  have := Module.Finite.equiv e.alg.toLinearEquiv
  have eq := P'.ideal
  subst I
  obtain ⟨β,_,b,δ,hb,sp,li,_⟩ := basis_through P'.span (isWeightedHomogeneous_one k wt)
    (fun h => P'.proper ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨D,src,ad⟩ := adapted_basis P'.graded hb sp li
  exact Spread.reynolds_of_models P e square D src ad (Spread.has_models P' hb sp li)

theorem GradedAction.split_rational (P : GradedAction k G A) (H : WeightedCI P.grade)
    {X Y : Rep.{z} k G} [FiniteDimensional k X] [FiniteDimensional k Y]
    (hx : RationalFor P X) (hy : RationalFor P Y)
    (f : X ⟶ Y) (inj : Function.Injective f.hom) : IsSplitMono f := by
  obtain ⟨I⟩ := P.reynolds H
  exact I.split hx hy f inj

theorem WeightedCI.split_rational {V : ℤ → Submodule k A} (H : WeightedCI V)
    {X Y : Rep.{z} k (group V)} [FiniteDimensional k X] [FiniteDimensional k Y]
    (hx : RationalFor (action V) X) (hy : RationalFor (action V) Y)
    (f : X ⟶ Y) (inj : Function.Injective f.hom) : IsSplitMono f :=
  (action V).split_rational H hx hy f inj

end Monodromy
