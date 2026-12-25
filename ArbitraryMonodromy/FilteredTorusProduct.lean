module

public import ArbitraryMonodromy.FilteredTorusGen

@[expose] public section

/-! Product charts and a disjoint open cover for the two components
of the intersection of the stereographic charts of the circle. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {π : C(Y,S)} {r : C(Y,X)}

def proj (π : C(Y,S)) (U : Set S) : C(π ⁻¹' U,U) :=
  MV.into π (fun _ hx => hx)

def snd (π : C(Y,S)) (r : C(Y,X)) (U : Set S) : C(π ⁻¹' U,X) :=
  r.comp (MV.inc (π ⁻¹' U))

/-- The mutually inverse assembly map and the projections of a product. -/
structure Split (π : C(Y,S)) (r : C(Y,X)) where
  put : C(S × X,Y)
  base (s : S) (x : X) : π (put (s,x)) = s
  second (s : S) (x : X) : r (put (s,x)) = x
  recover (y : Y) : put (π y,r y) = y

namespace Split

def restrict (h : Split π r) (U : Set S) : Split (proj π U) (snd π r U) where
  put := ⟨fun p => ⟨h.put (p.1.val,p.2),show π (h.put (p.1.val,p.2)) ∈ U from
    (h.base p.1.val p.2).symm ▸ p.1.property⟩,
    (h.put.continuous.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      continuous_snd)).subtype_mk _⟩
  base _ _ := Subtype.ext (h.base _ _)
  second _ _ := h.second _ _
  recover _ := Subtype.ext (h.recover _)

def homeo (h : Split π r) : Y ≃ₜ S × X where
  toFun y := (π y,r y)
  invFun := h.put
  left_inv := h.recover
  right_inv _ := Prod.ext (h.base _ _) (h.second _ _)
  continuous_toFun := π.continuous.prodMk r.continuous
  continuous_invFun := h.put.continuous

theorem contractible (h : Split π r) [ContractibleSpace S] [ContractibleSpace X] :
    ContractibleSpace Y := h.homeo.contractibleSpace

theorem homotopy (h : Split π r) [ContractibleSpace S] :
    ∃ e : ContinuousMap.HomotopyEquiv Y X, e.toFun = r := by
  obtain ⟨s,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic S).mp inferInstance
  let f : C(X,Y) := ⟨fun x => h.put (s,x),
    h.put.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let G : (ContinuousMap.id Y).Homotopy (f.comp r) :=
    { toFun := fun p => h.put (H (p.1,π p.2),r p.2)
      continuous_toFun := h.put.continuous.comp
        ((H.continuous.comp (continuous_fst.prodMk (π.continuous.comp continuous_snd))).prodMk
          (r.continuous.comp continuous_snd))
      map_zero_left := fun y => (congrArg (fun z => h.put (z,r y)) (H.map_zero_left (π y))).trans
        (h.recover y)
      map_one_left := fun y => congrArg (fun z => h.put (z,r y)) (H.map_one_left (π y)) }
  have eq : r.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => h.second s x
  exact ⟨⟨r,f,⟨G.symm⟩,eq ▸ ContinuousMap.Homotopic.refl _⟩,rfl⟩

theorem bijective (h : Split π r) [ContractibleSpace S] (k : Type) [Field k] (i : ℕ) :
    Function.Bijective (mapH k r i) := by
  obtain ⟨e,he⟩ := h.homotopy
  rw [← he]
  exact (homotopyEquiv (ModuleCat.of k k) e i).bijective

end Split

structure Separate (S : Type) [TopologicalSpace S] where
  A : Set S
  B : Set S
  openA : IsOpen A
  openB : IsOpen B
  cover : A ∪ B = Set.univ
  disjoint : IsEmpty (A ∩ B : Set S)
  left : ContractibleSpace A
  right : ContractibleSpace B

def Separate.pull (s : Separate S) (h : Split π r) [ContractibleSpace X] :
    Separate Y where
  A := π ⁻¹' s.A
  B := π ⁻¹' s.B
  openA := s.openA.preimage π.continuous
  openB := s.openB.preimage π.continuous
  cover := by rw [← Set.preimage_union,s.cover,Set.preimage_univ]
  disjoint := ⟨fun x => s.disjoint.false ⟨π x.val,x.property⟩⟩
  left := by have := s.left; exact (h.restrict s.A).contractible
  right := by have := s.right; exact (h.restrict s.B).contractible

open Sphere

def separate_zero : Separate (sphere 0) := by
  have he : Module.finrank ℝ (Eucl (0+1)) = 0+1 := eucl_rank _
  letI : Fact (Module.finrank ℝ (Eucl (0+1)) = 0+1) := ⟨he⟩
  let p := (pole 0 he).some
  exact ⟨chartSet p,chartSet (-p),chart_open _,chart_open _,cover p,
    empty_overlap p,Sphere.contractible 0 p,Sphere.contractible 0 (-p)⟩

def ofHomeo (e : Y ≃ₜ S × X) :
    Split (ContinuousMap.fst.comp e.toContinuousMap) (ContinuousMap.snd.comp e.toContinuousMap) :=
  ⟨e.symm.toContinuousMap,fun s x => congrArg Prod.fst (e.apply_symm_apply (s,x)),
    fun s x => congrArg Prod.snd (e.apply_symm_apply (s,x)),e.symm_apply_apply⟩

def circlePoint : Shell ℂ := ⟨1,by simp⟩

abbrev U := chartSet circlePoint
abbrev V := chartSet (-circlePoint)

theorem contractibleU : ContractibleSpace U := by
  have : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨_root_.Complex.finrank_real_complex⟩
  exact Sphere.contractible 1 _

theorem contractibleV : ContractibleSpace V := by
  have : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨_root_.Complex.finrank_real_complex⟩
  exact Sphere.contractible 1 _

def separate : Separate (U ∩ V : Set (Shell ℂ)) := by
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨_root_.Complex.finrank_real_complex⟩
  letI : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) 0).contractibleSpace ⟨1,one_pos⟩
  let e := (punctured 1 circlePoint).trans (homeomorphSphereProd (Eucl 1) 1 one_pos)
  exact separate_zero.pull (ofHomeo e)

end Monodromy.Singular.Torus
