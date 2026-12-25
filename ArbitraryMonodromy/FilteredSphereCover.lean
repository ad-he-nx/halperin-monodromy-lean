module

public import ArbitraryMonodromy.FilteredMVComponents
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! Stereographic charts at antipodal poles form an open cover by
contractible sets. Their intersection is homotopy equivalent to a
sphere of one lower dimension. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open Module
universe u v
variable {k : Type u} [Field k]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Shell (E : Type v) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

abbrev sphere (n : ℕ) := Shell (Eucl (n+1))

def chartSet (p : Shell E) : Set (Shell E) := {p}ᶜ

omit [InnerProductSpace ℝ E] in
lemma chart_open (p : Shell E) : IsOpen (chartSet p) := isClosed_singleton.isOpen_compl

lemma cover (p : Shell E) : chartSet p ∪ chartSet (-p) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x = p
  · subst x
    exact .inr (ne_neg_of_mem_sphere ℝ one_ne_zero p)
  · exact .inl h

abbrev overlap (p : Shell E) := (chartSet p ∩ chartSet (-p) : Set (Shell E))

def antipode (p : Shell E) : chartSet p := ⟨-p,(ne_neg_of_mem_sphere ℝ one_ne_zero p).symm⟩

def nested (p : Shell E) : overlap p ≃ₜ {x : chartSet p // x ≠ antipode p} where
  toFun x := ⟨⟨x.val,x.property.1⟩,fun h => x.property.2 (congrArg Subtype.val h)⟩
  invFun x := ⟨x.val.val,x.val.property,fun h => x.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _

section Chart
variable (n : ℕ) [Fact (finrank ℝ E = n+1)]

def chart (p : Shell E) : chartSet p ≃ₜ Eucl n :=
  (Homeomorph.setCongr (stereographic'_source (n:=n) p).symm).trans
    ((stereographic' n p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n:=n) p)).trans (Homeomorph.Set.univ _)))

lemma antipode_chart (p : Shell E) : chart n p (antipode p) = 0 := by
  change stereographic' n p (-p) = 0
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
            (ne_zero_of_mem_unit_sphere p)).repr
  change e (stereographic (norm_eq_of_mem_sphere p) (-p)) = 0
  rw [stereographic_apply_neg,map_zero]

def punctured (p : Shell E) : overlap p ≃ₜ ↥({0}ᶜ : Set (Eucl n)) :=
  (nested p).trans ((chart n p).subtype (fun x => by
    change x ≠ antipode p ↔ chart n p x ≠ 0
    rw [← antipode_chart n p,ne_eq,ne_eq,(chart n p).injective.eq_iff]))

include n in
lemma contractible (p : Shell E) : ContractibleSpace (chartSet p) :=
  (chart n p).contractibleSpace

end Chart

lemma empty_overlap [Fact (finrank ℝ E = 0+1)] (p : Shell E) : IsEmpty (overlap p) := by
  refine ⟨fun x => ?_⟩
  have y := punctured 0 p x
  exact y.property (Subsingleton.elim y.val 0)

def shrink (X : Type v) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv (X × ↥(Set.Ioi (0 : ℝ))) X :=
  have : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (𝕜 := ℝ) 0).contractibleSpace ⟨1,one_pos⟩
  ((ContinuousMap.HomotopyEquiv.refl X).prodCongr
    (ContractibleSpace.hequiv_unit' (X:=↥(Set.Ioi (0 : ℝ)))).some).trans
      (Homeomorph.prodUnique X Unit).toHomotopyEquiv

def equator (n : ℕ) [Fact (finrank ℝ E = n+2)] (p : Shell E) :
    ContinuousMap.HomotopyEquiv (overlap p) (sphere n) :=
  ((punctured (n+1) p).trans (homeomorphSphereProd (Eucl (n+1)) 1 one_pos)).toHomotopyEquiv.trans
    (shrink _)

lemma sphere_connected (n : ℕ) : PathConnectedSpace (sphere (n+1)) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace,Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_of_le (Nat.succ_pos n)

lemma acyclic (k : Type u) [Field k] (p : Shell E) :
    MV.Acyclic k (chartSet p) (chartSet (-p)) :=
  MV.acyclic k (chart_open _) (chart_open _) (cover p)

end Monodromy.Singular.Sphere
