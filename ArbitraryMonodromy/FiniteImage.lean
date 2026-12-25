module

public import ArbitraryMonodromy.Main
public import ArbitraryMonodromy.Symmetry

@[expose] public section

/-! Average over the image of monodromy, retaining the original group
and all of its coefficient systems. Neither faithfulness nor finiteness
of the fundamental group is required. -/

noncomputable section
namespace Monodromy
open Module CategoryTheory MvPolynomial
universe u v w z
variable {k : Type u} [Field k] {G : Type z} [Group G]
    {A : Type*} [CommRing A] [Algebra k A]

namespace GradedAction
variable (P : GradedAction k G A)

abbrev kernel := P.rep.asGroupHom.ker

lemma kernel_iff (g : G) : g ∈ P.kernel ↔ P.rep g = 1 := by
  rw [kernel, MonoidHom.mem_ker, ← Representation.asGroupHom_apply]
  exact ⟨fun h => by rw [h]; rfl, fun h => Units.ext h⟩

lemma finite_image [FiniteDimensional k A] [Finite k] : Finite (G ⧸ P.kernel) := by
  have := Module.finite_of_finite k (M := A)
  have : Finite (Module.End k A) := Finite.of_injective
    (fun f : Module.End k A => (f : A → A)) DFunLike.coe_injective
  exact Finite.of_injective _ (QuotientGroup.quotientKerEquivRange P.rep.asGroupHom).injective

lemma trivial_ends (s : ℤ) {g : G} (hg : g ∈ P.kernel) (x : (P.data s).E) :
    (P.data s).E.ρ g x = x := by
  change P.shifts s at x
  change P.ends s g x = x
  apply Subtype.ext
  ext a
  change P.rep g (x.val (P.rep g⁻¹ a)) = x.val a
  rw [(P.kernel_iff _).mp hg, (P.kernel_iff _).mp (P.kernel.inv_mem hg)]
  rfl

lemma trivial_binary (s : ℤ) {g : G} (hg : g ∈ P.kernel) (x : (P.data s).B) :
    (P.data s).B.ρ g x = x := by
  change A →ₗ[k] A →ₗ[k] A at x
  change P.binary g x = x
  ext a b
  change P.rep g (x (P.rep g⁻¹ a) (P.rep g⁻¹ b)) = x a b
  rw [(P.kernel_iff _).mp hg, (P.kernel_iff _).mp (P.kernel.inv_mem hg)]
  rfl

lemma split_image [Finite (G ⧸ P.kernel)] (s : ℤ) (hc : (Nat.card (G ⧸ P.kernel) : k) ≠ 0)
    (inj : Function.Injective (P.data s).defect.hom) : IsSplitMono (P.data s).defect := by
  apply split_over_cosets _ P.kernel hc (P.data s).defect.hom.toLinearMap.leftInverse
  · exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr inj)
  · intro g hg y
    rw [P.trivial_binary s hg, P.trivial_ends s hg]

theorem image_order [Finite (G ⧸ P.kernel)] [FiniteDimensional k A] [Nontrivial A]
    (p : ℕ) [CharP k p] [hp : Fact p.Prime] (dim : finrank k A < p)
    {m : ℤ} (du : Duality P.grade m)
    (vanish : ∀ D : Derivation k A A, IsNilpotent D.toLinearMap →
      D.toLinearMap ∈ P.shifts 0 → D = 0) : (Nat.card (G ⧸ P.kernel) : k) ≠ 0 := by
  intro hc
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ P.kernel) p
    ((CharP.cast_eq_zero_iff k p _).mp hc)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  have ord : P.rep a ^ p = 1 := by
    rw [← map_pow, ← P.kernel_iff, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
      ← hg, pow_orderOf_eq_one]
  have hne : P.rep a ≠ 1 := by
    intro he
    have H := (QuotientGroup.eq_one_iff _).mpr ((P.kernel_iff a).mpr he)
    exact hp.out.ne_one (hg.symm.trans (orderOf_eq_one_iff.mpr H))
  obtain ⟨D, ne, nil, hs⟩ :=
    du.prime_derivation p dim ord hne (P.mul a) (P.stable a)
  exact ne (vanish D nil (fun i x hx => by rw [sub_zero]; exact hs i x hx))

end GradedAction

variable {ι : Type*} [Fintype ι] {C : Type v} {E : Pages.Family.{u,v,w} k C}
local notation "S" => MvPolynomial ι k
variable {wt : ι → ℤ} {I : Ideal (MvPolynomial ι k)} {F : List (MvPolynomial ι k)}

/-- The prime-field collapse reduction with arbitrary monodromy. Given a
finite minimal complete-intersection presentation, it only needs the local
branch inputs of §3 and the topological coefficient package of §1. -/
theorem finite_field_collapse [Finite k] (p : ℕ) [CharP k p] [hp : Fact p.Prime]
    [FiniteDimensional k (S ⧸ I)] (dim : finrank k (S ⧸ I) < p)
    (P : Presentation wt I F) (square : F.length = Fintype.card ι)
    (rows : BranchInput wt I F.length p)
    (act : GradedAction k G (S ⧸ I)) (gr : act.grade = piece wt I)
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E := by
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr P.proper
  have := act.finite_image
  have du : Duality act.grade (Presentation.formalDimension wt F) :=
    gr.symm ▸ P.dimension_duality square
  have hc : (Nat.card (G ⧸ act.kernel) : k) ≠ 0 := by
    apply act.image_order p dim du
    intro D nil hD
    apply P.nilpotent p hp.out.one_lt rows nil
    unfold HasShift
    rw [← gr]
    exact hD
  apply collapse_of_vanishing act support pairs
  · intro s hs _ D hD
    apply P.negative p hp.out.one_lt (rows _ rfl P) hs
    unfold HasShift
    rw [← gr]
    exact hD
  · exact fun s _ _ => act.split_image s hc

end Monodromy
