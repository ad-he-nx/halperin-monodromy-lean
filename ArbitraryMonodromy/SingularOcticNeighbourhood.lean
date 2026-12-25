module

public import ArbitraryMonodromy.SingularOcticShrink

@[expose] public section

/-! The second open set in the orbit-space cover and the equivariant
deformation of its inverse image onto the finite two-torsion subset. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus Topology Set
open scoped unitInterval

def W : Set T := {x | ∀ i, safe (x i)}
def V : Set X := q '' W

lemma openW : IsOpen W := by
  have he : W = ⋂ i : Fin 4, {x : T | x i+x i ≠ (cut:Base)} :=
    Set.ext fun x => by rw [mem_iInter]; rfl
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i).add (continuous_apply i)) continuous_const

lemma openV : IsOpen V := open_q _ openW
lemma D_subset : D ⊆ W := fun _ h i => (order_two (h i)).1
lemma B_subset : B ⊆ V := image_mono D_subset

lemma cover : U ∪ V = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ B
  · exact .inr (B_subset hx)
  · exact .inl hx

lemma rot_mem {x : T} (h : x ∈ W) : rot x ∈ W := by
  intro i
  fin_cases i
  · exact h 1
  · exact h 2
  · exact h 3
  · exact (safe_neg (h 0)).1

lemma powers_mem (n : ℕ) {x : T} (h : x ∈ W) : (rot ^ n) x ∈ W := by
  induction n with
  | zero => rw [pow_zero]; exact h
  | succ n ih => rw [pow_succ',Homeomorph.mul_apply]; exact rot_mem ih

lemma preV : q ⁻¹' V = W := by
  apply Set.Subset.antisymm _ (subset_preimage_image _ _)
  rintro x ⟨y,hy,hxy⟩
  obtain ⟨n,_,rfl⟩ := q_eq.mp hxy
  exact powers_mem n hy

def shrink (t : I) (x : T) : T := fun i => slide t (x i)

lemma shrink_mem (t : I) {x : T} (h : x ∈ W) : shrink t x ∈ W :=
  fun i => slide_mem t (h i)

lemma shrink_zero (x : T) : shrink 0 x = x := funext fun _ => slide_zero _

lemma shrink_one (x : T) : shrink 1 x ∈ D := fun _ => slide_one _

lemma shrink_fixed (t : I) {x : T} (h : x ∈ D) : shrink t x = x :=
  funext fun i => slide_fixed t (h i)

lemma shrink_rot (t : I) {x : T} (h : x ∈ W) :
    shrink t (rot x) = rot (shrink t x) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact slide_neg t (h 0)

lemma shrink_powers (t : I) (n : ℕ) {x : T} (h : x ∈ W) :
    shrink t ((rot ^ n) x) = (rot ^ n) (shrink t x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Homeomorph.mul_apply,Homeomorph.mul_apply,
      shrink_rot t (powers_mem _ h),ih]

lemma shrink_equivariant (t : I) (g : G) {x : T} (h : x ∈ W) :
    shrink t (g • x) = g • shrink t x := by
  obtain ⟨n,_,e⟩ := powers g
  rw [← show g.val x = g • x from rfl,← show g.val (shrink t x) = g • shrink t x from rfl,← e]
  exact shrink_powers t n h

abbrev Above := ↥(q ⁻¹' V)

lemma above_mem (x : Above) : x.val ∈ W := preV ▸ x.property

lemma shrink_above (t : I) (x : Above) : shrink t x.val ∈ q ⁻¹' V :=
  preV.symm.subset (shrink_mem t (above_mem x))

def motion : C(I × Above,Above) where
  toFun x := ⟨shrink x.1 x.2.val,shrink_above x.1 x.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have hc : Continuous fun y : I × Above => y.2.val i :=
      (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
    have hd : Continuous fun y : I × Above => coord (y.2.val i) :=
      continuous_iff_continuousAt.mpr fun y =>
        (coord_continuous (above_mem y.2 i)).comp
          (f := fun z : I × Above => z.2.val i) hc.continuousAt
    exact hc.sub ((AddCircle.continuous_mk' (1:ℝ)).comp
      (((continuous_subtypeVal.comp continuous_fst).mul hd).div_const 2))

end Monodromy.Singular.Octic
