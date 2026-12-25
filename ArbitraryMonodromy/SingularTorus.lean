module

public import ArbitraryMonodromy.SingularDiskSerre
public import ArbitraryMonodromy.SingularTransport
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ZMultiples

@[expose] public section

/-! Mapping tori over the additive circle. The convention for the deck
action makes [1,z] equal to [0,φ(z)]. Translation in the real coordinate
descends to a jointly continuous action. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open Topology Set
universe u
variable {Z : Type u} [TopologicalSpace Z] (φ : Z ≃ₜ Z)

abbrev Base := AddCircle (1 : ℝ)

def deck (j : ℤ) : C(ℝ × Z,ℝ × Z) where
  toFun p := (p.1-j,(φ^j) p.2)

lemma deck_zero (p : ℝ × Z) : deck φ 0 p = p := by
  simp [deck]

lemma deck_add (j k : ℤ) (p : ℝ × Z) : deck φ (j+k) p = deck φ j (deck φ k p) := by
  simp [deck,zpow_add,Homeomorph.mul_apply]
  ring

def relation : Setoid (ℝ × Z) where
  r p q := ∃ j : ℤ, deck φ j p = q
  iseqv := {
    refl p := ⟨0,deck_zero φ p⟩
    symm := by
      rintro p _ ⟨j,rfl⟩
      exact ⟨-j,by rw [← deck_add,neg_add_cancel,deck_zero]⟩
    trans := by
      rintro p _ _ ⟨j,rfl⟩ ⟨k,rfl⟩
      exact ⟨k+j,deck_add φ k j p⟩
  }

abbrev Total := Quotient (relation φ)

def mk : ℝ × Z → Total φ := Quotient.mk _

lemma mk_eq {p q : ℝ × Z} : mk φ p = mk φ q ↔ ∃ j : ℤ, deck φ j p = q :=
  Quotient.eq

lemma periodic (t : ℝ) (z : Z) : mk φ (t+1,z) = mk φ (t,φ z) :=
  (mk_eq φ).mpr ⟨1,by simp [deck]⟩

lemma quotient_map : IsOpenQuotientMap (mk φ) := by
  have q : IsQuotientMap (mk φ) := isQuotientMap_quotient_mk'
  refine ⟨q.surjective,q.continuous,?_⟩
  intro U hU
  apply q.isOpen_preimage.mp
  have e : mk φ ⁻¹' (mk φ '' U) = ⋃ j : ℤ, deck φ j ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨j,rfl⟩ := (mk_eq φ).mp he.symm
      exact mem_iUnion.mpr ⟨j,hy⟩
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact ⟨_,hj,((mk_eq φ).mpr ⟨j,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun j => hU.preimage (deck φ j).continuous

def proj : C(Total φ,Base) where
  toFun := Quotient.lift (fun p : ℝ × Z => (p.1 : Base)) (by
    rintro p _ ⟨j,rfl⟩
    change (p.1 : Base) = ((p.1 - j : ℝ) : Base)
    have h : ((j:ℝ) : Base) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨j,by simp⟩
    rw [AddCircle.coe_sub,h,sub_zero])
  continuous_toFun := (quotient_map φ).isQuotientMap.continuous_iff.mpr
    ((AddCircle.continuous_mk' _).comp continuous_fst)

lemma proj_mk (p : ℝ × Z) : proj φ (mk φ p) = (p.1 : Base) := rfl

def translate (s : ℝ) : Total φ → Total φ :=
  Quotient.lift (fun p => mk φ (s+p.1,p.2)) (by
    rintro p _ ⟨j,rfl⟩
    apply (mk_eq φ).mpr
    exact ⟨j,Prod.ext (by change s+p.1-j = s+(p.1-j); ring) rfl⟩)

lemma translate_mk (s : ℝ) (p : ℝ × Z) :
    translate φ s (mk φ p) = mk φ (s+p.1,p.2) := rfl

lemma translate_zero (x : Total φ) : translate φ 0 x = x := by
  obtain ⟨p,rfl⟩ := (quotient_map φ).surjective x
  rw [translate_mk,zero_add]

lemma translate_add (s t : ℝ) (x : Total φ) :
    translate φ (s+t) x = translate φ s (translate φ t x) := by
  obtain ⟨p,rfl⟩ := (quotient_map φ).surjective x
  simp [translate_mk,add_assoc]

lemma proj_translate (s : ℝ) (x : Total φ) :
    proj φ (translate φ s x) = (s:Base) + proj φ x := by
  obtain ⟨p,rfl⟩ := (quotient_map φ).surjective x
  exact AddCircle.coe_add _ _ _

lemma translate_continuous : Continuous (fun p : ℝ × Total φ => translate φ p.1 p.2) := by
  apply (IsOpenQuotientMap.id.prodMap (quotient_map φ)).isQuotientMap.continuous_iff.mpr
  exact (quotient_map φ).continuous.comp
    (show Continuous (fun p : ℝ × (ℝ × Z) => (p.1+p.2.1,p.2.2)) by fun_prop)

end Monodromy.Singular.MappingTorus
