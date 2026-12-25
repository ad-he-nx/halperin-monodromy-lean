module

public import ArbitraryMonodromy.SuspensionHomotopy

@[expose] public section

/-! The two open cones are contractible. The overlap retracts naturally onto the equator. -/

noncomputable section
namespace Monodromy.Singular.Suspension
open Topology Set
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]

lemma cone {P : I → Prop} {r : I} (h : Admissible P r) (ep : r = 0 ∨ r = 1)
    (hr : P r) [Nonempty X] : ContractibleSpace (band X P) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let c : band X P := ⟨q (r,x),hr⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨c,?_⟩
  have he : (⟨fun a => slide h (1,a), (slide_continuous h).comp
      (continuous_const.prodMk continuous_id)⟩ : C(band X P,band X P)) =
        ContinuousMap.const (band X P) c := by
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change q (mix 1 (height a.val) r,(rep a.val).2) = q (r,x)
    rw [mix_one]
    exact eq.mpr ⟨rfl, ep.imp_right Or.inl⟩
  rw [← he]
  exact ⟨hom h⟩

lemma coneU [Nonempty X] : ContractibleSpace (U X) :=
  cone (P := fun t => t ≠ 1) (r := 0)
    ⟨isOpen_ne_fun continuous_id continuous_const,
     fun s _ t => mix_ne_one s t zero_ne_one,
     fun _ => rfl,fun a => (a rfl).elim⟩ (.inl rfl) zero_ne_one

lemma coneV [Nonempty X] : ContractibleSpace (V X) :=
  cone (P := fun t => t ≠ 0) (r := 1)
    ⟨isOpen_ne_fun continuous_id continuous_const,
     fun s _ t => mix_ne_zero s t one_ne_zero,
     fun a => (a rfl).elim,fun _ => rfl⟩ (.inr rfl) one_ne_zero

def mid : I := ⟨1/2, by constructor <;> norm_num⟩
def inside (s : I) := s ≠ 1 ∧ s ≠ 0
lemma mid_inside : inside mid := by
  constructor <;> intro e <;> have he := congrArg Subtype.val e <;> norm_num [mid] at he

lemma admissible : Admissible inside mid where
  open_set := (isOpen_ne_fun continuous_id continuous_const).inter
    (isOpen_ne_fun continuous_id continuous_const)
  stable s _ h := ⟨mix_ne_one s h.1 mid_inside.1,mix_ne_zero s h.2 mid_inside.2⟩
  left h := (h.2 rfl).elim
  right h := (h.1 rfl).elim

abbrev overlap (X : Type) [TopologicalSpace X] := ↥(U X ∩ V X : Set (Space X))

lemma eq_rep (p : I × X) (h : q p ∈ U X ∩ V X) : (rep (q p)).2 = p.2 := by
  have he := (eq.mp (rep_q (q p))).2
  rw [rep_height] at he
  exact (he.resolve_left h.2).resolve_left h.1

def read : C(overlap X,X) where
  toFun x := (rep x.val).2
  continuous_toFun := by
    apply (restriction _ (openU.inter openV)).continuous_iff.mpr
    change Continuous fun a : above (U X ∩ V X) => (rep (q a.val)).2
    have hr (a : above (U X ∩ V X)) : (rep (q a.val)).2 = a.val.2 := eq_rep _ a.property
    simp_rw [hr]
    fun_prop

lemma of_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f g : C(A,B)} (h : f = g) : f.Homotopic g := by rw [h]

def equator : ContinuousMap.HomotopyEquiv (U X ∩ V X : Set (Space X)) X where
  toFun := read
  invFun := ⟨fun x => ⟨q (mid,x),mid_inside⟩,
    (quotient.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := by
    let j : C(X,overlap X) := ⟨fun x => ⟨q (mid,x),mid_inside⟩,
      (quotient.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    have he : j.comp read = (⟨fun a => slide admissible (1,a), (slide_continuous admissible).comp
        (continuous_const.prodMk continuous_id)⟩ : C(band X inside,band X inside)) := by
      apply ContinuousMap.ext
      intro a
      apply Subtype.ext
      change q (mid,(rep a.val).2) = q (mix 1 (height a.val) mid,(rep a.val).2)
      rw [mix_one]
    change (j.comp read).Homotopic _
    rw [he]
    exact ⟨(hom admissible).symm⟩
  right_inv := by
    apply of_eq
    exact ContinuousMap.ext fun x => eq_rep (mid,x) mid_inside

theorem comm (f : C(X,X)) :
    (equator.toFun.comp (MV.interMap (U := U X) (V := V X) (map f) (mapU f) (mapV f))).Homotopic
      (f.comp equator.toFun) := by
  apply of_eq
  apply ContinuousMap.ext
  rintro ⟨x,hx⟩
  obtain ⟨p,rfl⟩ := quotient.surjective x
  change (rep (q (p.1,f p.2))).2 = f (rep (q p)).2
  rw [eq_rep p hx,eq_rep (p.1,f p.2) (show q (p.1,f p.2) ∈ U X ∩ V X from hx)]

end Monodromy.Singular.Suspension

