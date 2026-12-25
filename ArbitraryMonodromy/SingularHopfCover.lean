module

public import ArbitraryMonodromy.SingularProjector
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-! A finite open cover of complex projective space by contractible
affine charts. We normalize a column of the rank-one projector so that
the chosen coordinate is one. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf
open Matrix
open scoped unitInterval ComplexOrder
variable {ι : Type} [Fintype ι] (i : ι)

def domain : Set (Lines ι) := {l | projector ι l i i ≠ 0}

lemma continuous_entry (j : ι) : Continuous (fun l : Lines ι => projector ι l j i) :=
  (continuous_apply i).comp ((continuous_apply j).comp (projector_continuous ι))

theorem open_domain : IsOpen (domain i) :=
  isOpen_ne_fun (continuous_entry i i) continuous_const

lemma entry (v : ι → ℂ) (hv : v ≠ 0) (j : ι) :
    projector ι (Projectivization.mk ℂ v hv) j i =
      ((star v ⬝ᵥ v)⁻¹ * star (v i)) * v j := by
  rw [projector_mk,rankOne,Matrix.smul_apply,vecMulVec_apply]
  change _ * (v j * star (v i)) = _
  ring

lemma mem_domain (v : ι → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ domain i ↔ v i ≠ 0 := by
  change projector ι _ i i ≠ 0 ↔ _
  rw [entry]
  constructor
  · intro h e
    rw [e,mul_zero] at h
    exact h rfl
  · intro h
    exact mul_ne_zero (mul_ne_zero
      (inv_ne_zero (mt dotProduct_star_self_eq_zero.mp hv)) (star_ne_zero.mpr h)) h

lemma exists_domain (l : Lines ι) : ∃ i : ι, l ∈ domain i := by
  induction l using Projectivization.ind with | h v hv =>
  by_contra! h
  exact hv (funext fun j => by simpa [mem_domain] using h j)

def coord : C(domain i,ι → ℂ) where
  toFun l j := (projector ι l.val i i)⁻¹ * projector ι l.val j i
  continuous_toFun := continuous_pi fun j =>
    (((continuous_entry i i).comp continuous_subtypeVal).inv₀ (fun x => x.property)).mul
      ((continuous_entry i j).comp continuous_subtypeVal)

lemma coord_one (l : domain i) : coord i l i = 1 :=
  inv_mul_cancel₀ (show projector ι l.val i i ≠ 0 from l.property)

omit [Fintype ι] in
lemma ne_zero {v : ι → ℂ} (hv : v i = 1) : v ≠ 0 := by
  intro h
  rw [h,Pi.zero_apply] at hv
  exact zero_ne_one hv

def line (v : ι → ℂ) (hv : v i = 1) : domain i :=
  ⟨Projectivization.mk ℂ v (ne_zero i hv),
    (mem_domain i v _).mpr (by rw [hv]; exact one_ne_zero)⟩

lemma line_coord (l : domain i) : line i (coord i l) (coord_one i l) = l := by
  apply Subtype.ext
  change Projectivization.mk ℂ _ _ = l.val
  refine Eq.trans ?_ l.val.mk_rep
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨(projector ι l.val i i)⁻¹ * ((star l.val.rep ⬝ᵥ l.val.rep)⁻¹ * star (l.val.rep i)),?_⟩
  ext j
  change _ * l.val.rep j = _ * projector ι l.val j i
  rw [mul_assoc,← entry i l.val.rep l.val.rep_ne_zero,l.val.mk_rep]

def center : domain i := line i (fun _ => 1) rfl

def interpolate : C(I × domain i,ι → ℂ) where
  toFun x j := (1 - (x.1.val:ℂ)) * coord i x.2 j + (x.1.val:ℂ)
  continuous_toFun := continuous_pi fun j => by
    have hc : Continuous fun x : I × domain i => coord i x.2 j :=
      (continuous_apply j).comp ((coord i).continuous.comp continuous_snd)
    fun_prop

lemma interpolate_one (x : I × domain i) : interpolate i x i = 1 := by
  change (1 - (x.1.val:ℂ)) * coord i x.2 i + _ = _
  rw [coord_one,mul_one,sub_add_cancel]

def shrink : ContinuousMap.Homotopy (ContinuousMap.id (domain i))
    (ContinuousMap.const (domain i) (center i)) where
  toFun x := line i (interpolate i x) (interpolate_one i x)
  continuous_toFun := (Projectivization.continuous_mk (K := ℂ)
    (interpolate i).continuous (fun x => ne_zero i (interpolate_one i x))).subtype_mk _
  map_zero_left l := by
    have he : interpolate i (0,l) = coord i l := by
      ext j
      simp [interpolate]
    change line i (interpolate i (0,l)) _ = l
    simpa [he] using line_coord i l
  map_one_left l := by
    have he : interpolate i (1,l) = fun _ => 1 := by
      ext j
      simp [interpolate]
    change line i (interpolate i (1,l)) _ = center i
    simp [he,center]

lemma contractible : ContractibleSpace (domain i) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨center i,⟨shrink i⟩⟩

theorem cover (ι : Type) [Fintype ι] :
    ∃ c : Finset (Set (Lines ι)), (∀ s ∈ c, IsOpen s ∧ ContractibleSpace s) ∧
      ⋃₀ (c : Set (Set (Lines ι))) = Set.univ := by
  classical
  refine ⟨Finset.univ.image domain,?_,?_⟩
  · intro s hs
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨open_domain j,contractible j⟩
  · apply Set.eq_univ_of_forall
    intro l
    obtain ⟨j,hj⟩ := exists_domain l
    exact Set.mem_sUnion.mpr ⟨domain j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hj⟩

end Monodromy.Projective.PU.Hopf
