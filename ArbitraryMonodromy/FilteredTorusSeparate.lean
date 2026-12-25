module

public import ArbitraryMonodromy.FilteredTorusProduct
public import ArbitraryMonodromy.DescendMVCup

@[expose] public section

/-! For the product of a space with two contractible components
and an arbitrary space, cohomology splits into a diagonal summand
and a summand obtained by multiplication by the first indicator. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {π : C(Y,S)} {r : C(Y,X)}

lemma ext_disjoint {A B : Set Y} (ha : IsOpen A) (hb : IsOpen B)
    (cov : A ∪ B = Set.univ) [IsEmpty (A ∩ B : Set Y)] {x y : H k Y i}
    (hu : mapH k (MV.inc A) i x = mapH k (MV.inc A) i y)
    (hv : mapH k (MV.inc B) i x = mapH k (MV.inc B) i y) : x = y := by
  have he : MV.restrictH k A B i x = MV.restrictH k A B i y := Prod.ext hu hv
  cases i with
  | zero => exact MV.restrict_zero_injective k cov he
  | succ i =>
    obtain ⟨z,hz⟩ := (MV.exact_connecting (MV.acyclic k ha hb cov) i (x-y)).mp
      (by rw [map_sub,he,sub_self])
    rw [MV.empty_zero z,map_zero] at hz
    exact sub_eq_zero.mp hz.symm

namespace Separate
variable (s : Separate S)

def indicator (s : Separate S) (k : Type) [Field k] : H k S 0 := by
  letI := s.disjoint
  exact (LinearEquiv.ofBijective _
    (MV.disjoint_zero (MV.acyclic k s.openA s.openB s.cover) s.cover)).symm (oneH k s.A,0)

lemma indicator_spec (k : Type) [Field k] :
    MV.restrictH k s.A s.B 0 (s.indicator k) = (oneH k s.A,0) := by
  have := s.disjoint
  exact (LinearEquiv.ofBijective _
    (MV.disjoint_zero (MV.acyclic k s.openA s.openB s.cover) s.cover)).apply_symm_apply _

lemma indicator_left (k : Type) [Field k] :
    mapH k (MV.inc s.A) 0 (s.indicator k) = oneH k s.A :=
  congrArg Prod.fst (s.indicator_spec k)

lemma indicator_right (k : Type) [Field k] :
    mapH k (MV.inc s.B) 0 (s.indicator k) = 0 :=
  congrArg Prod.snd (s.indicator_spec k)

lemma not_scalar (c : k) : c • oneH k S ≠ s.indicator k := by
  intro hc
  have := s.left
  have := s.right
  have h₁ := (congrArg (mapH k (MV.inc s.A) 0) hc).trans (s.indicator_left k)
  have h₂ := (congrArg (mapH k (MV.inc s.B) 0) hc).trans (s.indicator_right k)
  rw [map_smul,MV.map_one] at h₁ h₂
  have ha : c = 1 := Contractible.one_injective (k:=k) (Classical.arbitrary s.A)
    (h₁.trans (one_smul k _).symm)
  have hb : c = 0 := Contractible.one_injective (k:=k) (Classical.arbitrary s.B)
    (h₂.trans (zero_smul k _).symm)
  exact one_ne_zero (ha.symm.trans hb)

def cross (π : C(Y,S)) (r : C(Y,X)) (n : ℕ) : H k X n →ₗ[k] H k Y n :=
  (scalarProduct (Nat.zero_add n) (mapH k π 0 (s.indicator k))).comp (mapH k r n)

lemma cross_res (π : C(Y,S)) (r : C(Y,X)) (A : Set S) (z : H k X n) :
    mapH k (MV.inc (π ⁻¹' A)) n (s.cross π r n z) =
      scalarProduct (Nat.zero_add n)
        (mapH k (proj π A) 0 (mapH k (MV.inc A) 0 (s.indicator k)))
        (mapH k (snd π r A) n z) := by
  rw [cross,LinearMap.comp_apply,scalarProduct_map,map_comp,map_comp,map_comp]
  rfl

lemma cross_left (π : C(Y,S)) (r : C(Y,X)) (z : H k X n) :
    mapH k (MV.inc (π ⁻¹' s.A)) n (s.cross π r n z) = mapH k (snd π r s.A) n z := by
  rw [s.cross_res,s.indicator_left,MV.map_one,scalarProduct_left]

lemma cross_right (π : C(Y,S)) (r : C(Y,X)) (z : H k X n) :
    mapH k (MV.inc (π ⁻¹' s.B)) n (s.cross π r n z) = 0 := by
  rw [s.cross_res,s.indicator_right,map_zero,LinearMap.map_zero₂]

theorem split (h : Split π r) (z : H k Y n) :
    ∃ x y, z = mapH k r n x + s.cross π r n y := by
  have := s.left
  have := s.right
  obtain ⟨a,ha⟩ := ((h.restrict s.A).bijective k n).2 (mapH k (MV.inc (π ⁻¹' s.A)) n z)
  obtain ⟨b,hb⟩ := ((h.restrict s.B).bijective k n).2 (mapH k (MV.inc (π ⁻¹' s.B)) n z)
  have : IsEmpty (π ⁻¹' s.A ∩ π ⁻¹' s.B : Set Y) :=
    ⟨fun y => s.disjoint.false ⟨π y.val,y.property⟩⟩
  refine ⟨b,a-b,ext_disjoint (s.openA.preimage π.continuous) (s.openB.preimage π.continuous)
    (by rw [← Set.preimage_union,s.cover,Set.preimage_univ]) ?_ ?_⟩
  · rw [map_add,s.cross_left,map_comp,map_sub,← ha]
    exact (add_sub_cancel _ _).symm
  · rw [map_add,s.cross_right,add_zero,map_comp,← hb]
    rfl

lemma cross_eq (h : Split π r) (x y : H k X n)
    (he : s.cross π r n x = mapH k r n y) : x = 0 := by
  have := s.left
  have := s.right
  have hb := congrArg (mapH k (MV.inc (π ⁻¹' s.B)) n) he
  rw [s.cross_right,map_comp] at hb
  have hy : y = 0 := ((h.restrict s.B).bijective k n).1 (hb.symm.trans (map_zero _).symm)
  have ha := congrArg (mapH k (MV.inc (π ⁻¹' s.A)) n) he
  rw [s.cross_left,hy,map_zero,map_zero] at ha
  exact ((h.restrict s.A).bijective k n).1 (ha.trans (map_zero _).symm)

end Separate
end Monodromy.Singular.Torus
