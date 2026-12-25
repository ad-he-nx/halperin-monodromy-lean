module

public import ArbitraryMonodromy.RationalHomotopy
public import ArbitraryMonodromy.RationalDetection
public import ArbitraryMonodromy.DescendDegree

@[expose] public section

/-! The comparison in terms of actual sphere maps and algebra homotopies. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular Singular.Sphere Singular.Hurewicz DGA.Pairing Module
open scoped Topology TensorProduct
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ}

theorem degree_exists (n : ℕ) (d : ℤ) :
    ∃ r : C(S n,S n), r (pt n) = pt n ∧ degree n r = d := by
  let G := Additive (π_ (n+2) (S n) (pt n))
  let t := TensorProduct.mk ℤ ℚ G 1
  let a : G := Additive.ofMul (⟦selfLoop n⟧ : π_ (n+2) (S n) (pt n))
  obtain ⟨p,hp⟩ := Quotient.exists_rep (d • a).toMul
  refine ⟨sphereMap p,sphereMap_pt p,?_⟩
  have he : Additive.ofMul (⟦p⟧ : π_ (n+2) (S n) (pt n)) = d • a :=
    congrArg Additive.ofMul hp
  rw [←degreeMap_apply]
  change degreeMap n (t (Additive.ofMul _)) = _
  erw [he,map_zsmul,map_zsmul]
  change d • degreeMap n (fundamental n) = _
  rw [fundamental_degree,zsmul_eq_mul,_root_.mul_one]

theorem degree_scales (r : C(S n,S n)) (x : Singular.H ℚ (S n) (n+2)) :
    orientation n (mapH ℚ r _ x) = degree n r * orientation n x := by
  let c := orientation n x
  have he : x = c • (orientation n).symm 1 := by
    apply (orientation n).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,_root_.mul_one]
  rw [he,map_smul,map_smul,map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,smul_eq_mul,
    _root_.mul_one,mul_comm]
  rfl

theorem functional_pre (a : AlgebraMap X n) (r : C(S n,S n)) :
    functional ((DGA.pull Cylinder.cone r).comp a) = degree n r • functional a := by
  apply LinearMap.ext
  intro v
  let x := hopf (rational_connected X).unit_ne (low (sphere_low n)) a v
  have eq := hopf_natural (rational_connected X).unit_ne (low (sphere_low n))
    (low (sphere_low n)) a ((DGA.pull Cylinder.cone r).comp a)
    (DGA.pull Cylinder.cone r) (fun _ _ => rfl) v
  rw [functional,LinearMap.comp_apply,←eq]
  change orientation n (rational (S n) _ ((DGA.pull Cylinder.cone r).mapH _ x)) =
    degree n r * orientation n (rational (S n) _ x)
  rw [rational_natural,degree_scales]

/-- Every algebraic sphere map becomes geometric up to homotopy after
precomposition with some based self-map of nonzero degree. -/
def Spatial (x : X) (n : ℕ) : Prop :=
  ∀ a : AlgebraMap X n, ∃ r : C(S n,S n), r (pt n) = pt n ∧ degree n r ≠ 0 ∧
    ∃ f : C(S n,X), f (pt n) = x ∧ Homotopic ((DGA.pull Cylinder.cone r).comp a) (pull f)

theorem spatial_iff (x : X) (n : ℕ) : Spatial x n ↔ Realizable x n := by
  constructor
  · intro h
    apply (realizable_iff x n).mpr
    apply (geometric_top x n).mpr
    intro a
    obtain ⟨r,_,hr,f,hf,he⟩ := h a
    apply ((geometric x n).smul_mem_iff hr).mp
    rw [←functional_pre,(homotopic_iff _ _).mp he]
    exact mem_geometric x f hf
  · intro h a
    obtain ⟨d,hd,f,hf,he⟩ := h a
    obtain ⟨r,hp,hr⟩ := degree_exists n d
    refine ⟨r,hp,hr.trans_ne (by exact_mod_cast hd),f,hf,?_⟩
    rw [homotopic_iff,functional_pre,hr,Int.cast_smul_eq_zsmul,he]

theorem spatial_iff_injective (x : X) (n : ℕ) [FiniteDimensional ℚ ((minimalForms X).Q (n+2))] :
    Spatial x n ↔ Function.Injective (pairing x n) :=
  (spatial_iff x n).trans (realizable_iff_injective x n)

attribute [local instance] sphere_simple

theorem spatial_sphere (n : ℕ) : Spatial (pt n) n := by
  have := (sphere_generator n).1
  exact (spatial_iff_injective (pt n) n).mpr (sphere_bijective n).1

end Monodromy.PL.Hopf

namespace Monodromy.PL
open Singular Singular.Fib LocalSystems Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem RationallyElliptic.spatial_iff [SimplyConnectedSpace Y] {y : Y}
    (ell : RationallyElliptic y) (pos : 0 < Pure.euler (Pure.numbers ℚ Y)) :
    CompleteIntersection Y ↔ ∀ᶠ i : ℕ in atTop, Hopf.Spatial y i := by
  rw [ell.structure_iff pos]
  exact ⟨fun h => h.mono (fun i => (Hopf.spatial_iff y i).mpr),
    fun h => h.mono (fun i => (Hopf.spatial_iff y i).mp)⟩

theorem collapse_of_spatial [PathConnectedSpace X] {π : C(Y,X)}
    (h : DiskLifting π) (b : X) [SimplyConnectedSpace (fibre π b)]
    (y : fibre π b) (ell : RationallyElliptic y)
    (realization : ∀ᶠ i : ℕ in atTop, Hopf.Spatial y i)
    (pos : 0 < Pure.euler (Pure.numbers ℚ (fibre π b))) :
    Pages.Collapse (sequence ℚ π).obj := by
  obtain ⟨_,_,_,M,c,e⟩ := (ell.spatial_iff pos).mpr realization
  exact h.theorem_one b M c e

end Monodromy.PL

