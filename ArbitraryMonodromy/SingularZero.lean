module

public import ArbitraryMonodromy.SingularData

@[expose] public section

/-! A zero-cochain has equal pullbacks to the two endpoints exactly
when it is a global section. Every path is represented by a one-simplex
using the homeomorphism of the standard simplex with the unit interval. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory Convexity
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {L : System k X}

def point (x : (C 0).obj L) (a : X) : L.obj ⟨a⟩ :=
  x (ContinuousMap.const _ a)

lemma point_simplex (x : (C 0).obj L) (σ : Simplex X 0) :
    point x (σ (first 0)) = x σ := by
  have H (σ : Simplex X 0) : ∃ a : X, σ = ContinuousMap.const _ a := by
    refine ⟨σ (first 0),ContinuousMap.ext fun p => congrArg σ ?_⟩
    exact (inferInstance : Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _
  obtain ⟨a,rfl⟩ := H σ
  rfl

def vertex (i : Fin 2) : Fin 1 →o Fin 2 := OrderHom.const _ i

lemma onDelta_vertex (i : Fin 2) :
    onDelta (vertex i) = ContinuousMap.const _ (StdSimplex.single i) := by
  apply ContinuousMap.ext
  intro p
  have hp : p = first 0 := (inferInstance : Subsingleton (StdSimplex ℝ (Fin 1))).elim _ _
  subst p
  exact StdSimplex.map_single 0 (vertex i)

lemma pull_vertex (x : (C 0).obj L) (i : Fin 2) (σ : Simplex X 1) :
    pull L (vertex i) x σ =
      (L.map (edge σ (StdSimplex.single i) (first 1))).hom
        (point x (σ (StdSimplex.single i))) := by
  rw [pull,onDelta_vertex]
  rfl

lemma forward (x : (C 0).obj L) (h : pull L (vertex 1) x = pull L (vertex 0) x)
    (σ : Simplex X 1) :
    (L.map (edge σ (StdSimplex.single 0) (StdSimplex.single 1))).hom
        (point x (σ (StdSimplex.single 0))) = point x (σ (StdSimplex.single 1)) := by
  have e := congrFun h σ
  rw [pull_vertex,pull_vertex,show first 1 = StdSimplex.single 0 from rfl,edge_refl,
      L.map_id,ModuleCat.hom_id,LinearMap.id_apply] at e
  rw [← e,← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,
    edge_trans,edge_refl,L.map_id,ModuleCat.hom_id,LinearMap.id_apply]

def intervalPath : Path (StdSimplex.single (R := ℝ) (0 : Fin 2)) (StdSimplex.single 1) where
  toContinuousMap := StdSimplex.homeomorphI.symm.toContinuousMap
  source' := StdSimplex.homeomorphI_symm_zero
  target' := StdSimplex.homeomorphI_symm_one

def asSimplex {a b : X} (γ : Path a b) : Simplex X 1 :=
  γ.toContinuousMap.comp StdSimplex.homeomorphI.toContinuousMap

lemma asSimplex_source {a b : X} (γ : Path a b) :
    asSimplex γ (StdSimplex.single 0) = a := by
  change γ (StdSimplex.homeomorphI (StdSimplex.single 0)) = a
  rw [StdSimplex.homeomorphI_single_zero,γ.source]

lemma asSimplex_target {a b : X} (γ : Path a b) :
    asSimplex γ (StdSimplex.single 1) = b := by
  change γ (StdSimplex.homeomorphI (StdSimplex.single 1)) = b
  rw [StdSimplex.homeomorphI_single_one,γ.target]

lemma edge_asSimplex {a b : X} (γ : Path a b) :
    edge (asSimplex γ) (StdSimplex.single 0) (StdSimplex.single 1) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        (γ.cast (asSimplex_source γ) (asSimplex_target γ))) := by
  have e : intervalPath.map (asSimplex γ).continuous =
      γ.cast (asSimplex_source γ) (asSimplex_target γ) := by
    apply Path.ext
    funext t
    change γ (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) = γ t
    rw [Homeomorph.apply_symm_apply]
  have h : segment (StdSimplex.single (0 : Fin 2)) (StdSimplex.single 1) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk intervalPath) :=
    (uniquePath _ _).elim _ _
  rw [edge,h,← e]
  rfl

lemma point_cast (x : (C 0).obj L) {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b)
    (h : (L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (γ.cast ha hb)))).hom (point x a') = point x b') :
    (L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ))).hom
      (point x a) = point x b := by
  subst a' b'
  exact h

lemma points_parallel (x : (C 0).obj L) (h : pull L (vertex 1) x = pull L (vertex 0) x)
    {a b : FundamentalGroupoid X} (g : a ⟶ b) :
    (L.map g).hom (point x a.as) = point x b.as := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient a.as b.as from g)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  rw [← hγ]
  have hσ := forward x h (asSimplex γ)
  rw [edge_asSimplex] at hσ
  exact point_cast x γ (asSimplex_source γ) (asSimplex_target γ) hσ

theorem equal_faces_iff (x : (C 0).obj L) :
    pull L (vertex 1) x = pull L (vertex 0) x ↔ ∃ u : Global L, sectionC 0 u = x := by
  constructor
  · intro h
    exact ⟨⟨fun a => point x a.as,fun g => points_parallel x h g⟩,funext (point_simplex x)⟩
  · rintro ⟨u,rfl⟩
    rw [pull_section,pull_section]

lemma section_injective (L : System k X) : Function.Injective (sectionC (L := L) 0) := by
  intro u v h
  exact Subtype.ext (funext fun a => congrFun h (ContinuousMap.const _ a.as))

end Monodromy.Singular
