module

public import ArbitraryMonodromy.RationalTower
public import ArbitraryMonodromy.SingularHopfNatural

@[expose] public section

/-! Algebraic realization and separation of the indecomposables in every degree. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder DGA.Minimal
variable {A C : DGA ℚ} {n i : ℕ}

namespace Augment
variable (A C : DGA ℚ) (hc : C.unit ≠ 0) (n : ℕ)

def map : ∀ i, (model C n).obj i →ₗ[ℚ] A.obj i
  | 0 => (LinearMap.toSpanSingleton ℚ _ A.unit).comp
      ((C.dual_unit hc).choose.comp ((compare C n).map 0))
  | _+1 => 0

lemma unit : map A C hc n 0 (model C n).unit = A.unit := by
  rw [map,LinearMap.comp_apply,LinearMap.comp_apply,Hom.map_unit,
    (C.dual_unit hc).choose_spec,LinearMap.toSpanSingleton_apply,one_smul]

def hom : (model C n).Hom A where
  map := map A C hc n
  map_unit := unit A C hc n
  map_d i x := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := (reduced C n).degreeZero x
      rw [map_smul,(model C n).closed,smul_zero,map_zero,map_smul,unit,map_smul,A.closed,smul_zero]
    | succ i =>
      change 0 = A.d _ 0
      rw [map_zero]
  map_mul i j l e x y := by
    cases i with
    | zero =>
      obtain rfl : l = j := by omega
      obtain ⟨c,rfl⟩ := (reduced C n).degreeZero x
      rw [LinearMap.map_smul₂,DGA.one_mul,map_smul,map_smul,unit,LinearMap.map_smul₂,DGA.one_mul]
    | succ i =>
      subst l
      rw [show map A C hc n (i+1) x = 0 from rfl,LinearMap.map_zero₂]
      cases j <;> rfl

end Augment

/-- Prescribing a class on each generator is unobstructed when the
target has no cohomology above the selected degree. -/
theorem prescribe (hc : C.unit ≠ 0) (ha : Low A n)
    (hi : ∀ i, n+2 < i → Subsingleton (A.H i))
    (φ : (limit C).Q (n+2) →ₗ[ℚ] A.H (n+2)) :
    ∃ f : (limit C).Hom A, hopf hc ha f = φ := by
  let G := generators C n
  let L := Augment.hom (cone A).A C hc n
  have zero (v : G.V) : L.map (n+3) (G.δ v) = 0 := rfl
  let z := (A.representatives _).comp (φ.comp (indecomposables C n).toLinearMap)
  let t : G.Test := ⟨A,(res A).comp L,(A.Z _).subtype.comp z,by
    intro v
    change A.d _ (z v).val = (res A).map (n+3) (L.map (n+3) (G.δ v))
    rw [zero,map_zero,A.closed_of_mem]⟩
  let g : (model C (n+1)).Hom A := t.lift
  obtain ⟨f,hf⟩ := extendFrom g (fun i h => hi i (by omega))
  let w : Witness f n := ⟨L,by
    intro i x
    rw [←inclusion_edge,hf]
    rfl⟩
  refine ⟨f,LinearMap.ext fun x => ?_⟩
  obtain ⟨v,rfl⟩ := (indecomposables C n).surjective x
  rw [hopf,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
    Witness.independent _ hc ha w]
  have hv : f.map (n+2) (generator C n v) = (z v).val :=
    hf _ (G.generator v)
  have he : w.invariant v = A.toH _ (z v) :=
    w.evaluate v 0 ((map_zero _).trans (zero v).symm) (z v)
      (by rw [map_zero,sub_zero,hv])
  exact he.trans (A.toH_representatives _)

theorem separates (hc : C.unit ≠ 0) (ha : Low A n)
    (hi : ∀ i, n+2 < i → Subsingleton (A.H i))
    [Nontrivial (A.H (n+2))] (x : (limit C).Q (n+2)) (hx : x ≠ 0) :
    ∃ f : (limit C).Hom A, hopf hc ha f x ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0 : A.H (n+2))
  have hl : ∃ l : Module.Dual ℚ ((limit C).Q (n+2)), l x ≠ 0 := by
    by_contra! h
    exact hx ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  obtain ⟨l,hl⟩ := hl
  obtain ⟨f,hf⟩ := prescribe hc ha hi (l.smulRight u)
  exact ⟨f,by rw [hf,LinearMap.smulRight_apply]; exact smul_ne_zero hl hu⟩

end Monodromy.PL.DGA.Pairing

