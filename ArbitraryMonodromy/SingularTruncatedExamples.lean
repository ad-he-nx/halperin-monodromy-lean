module

public import ArbitraryMonodromy.SingularTruncatedCollapse
public import ArbitraryMonodromy.DescendHopf
public import ArbitraryMonodromy.TwoOpenSimple

@[expose] public section

/-! Applications to actual even-dimensional spheres and complex
projective spaces. Simple connectivity of projective space follows by
lifting paths with prescribed endpoints in the Hopf fibration. -/

noncomputable section
namespace Monodromy.Singular.Sphere
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem simply_connected (n : ℕ) (dim : finrank ℝ E = n+1+2) :
    SimplyConnectedSpace (Shell E) := by
  have : PathConnectedSpace (Shell E) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    apply isPathConnected_sphere _ _ zero_le_one
    exact Module.one_lt_rank_of_one_lt_finrank (by rw [dim]; omega)
  have : Fact (finrank ℝ E = n+1+2) := ⟨dim⟩
  obtain ⟨p⟩ := pole (n+2) dim
  have := contractible (n+2) p
  have := contractible (n+2) (-p)
  have := sphere_connected n
  exact TwoOpen.pieces (chart_open p) (chart_open (-p)) (cover p)
    (isPathConnected_iff_pathConnectedSpace.mpr (TwoOpen.retract (equator (n+1) p)))

open PL PL.DGA

theorem even_generators (n : ℕ) (dim : finrank ℝ E = n+1+2) (even : Even (n+2)) :
    Nat.card (Minimal.Index (rationalForms (Shell E))) = 2 ∧
    ∀ i, finrank ℚ (Minimal.generators (rationalForms (Shell E)) i).V =
      if i+2=n+2 ∨ i+2=2*(n+2)-1 then 1 else 0 := by
  have := simply_connected n dim
  have p := Fib.Sphere.powers (top ℚ (n+1) dim) (positive ℚ (n+1) dim)
  exact ⟨p.exactly_two even,fun i => (p.count even i).2⟩

end Monodromy.Singular.Sphere

namespace Monodromy.Projective.PU.Hopf
open Singular PL PL.DGA Module
open scoped unitInterval

private lemma descend {X : Type} [TopologicalSpace X] {a b c d : X}
    (p q : Path a b) (u v : Path c d) (hu : ∀ t, u t = p t) (hv : ∀ t, v t = q t)
    (h : u.Homotopic v) : p.Homotopic q := by
  have hc : c = a := u.source.symm.trans ((hu 0).trans p.source)
  have hd : d = b := u.target.symm.trans ((hu 1).trans p.target)
  subst c d
  rwa [Path.ext (funext hu),Path.ext (funext hv)] at h

theorem simply_connected (n : ℕ) (hn : 0 < n) :
    SimplyConnectedSpace (Lines (Unit ⊕ Fin n)) := by
  have hs : SimplyConnectedSpace (S (Unit ⊕ Fin n)) :=
    Singular.Sphere.simply_connected (2*n-1) (by rw [dim_S]; omega)
  refine simply_connected_iff_paths_homotopic'.mpr ⟨connected_base _,?_⟩
  intro a b p q
  obtain ⟨u,u₀,u₁,hu⟩ := path_lift p
  obtain ⟨v,v₀,v₁,hv⟩ := path_lift q
  let r : Path (representative a) (representative b) := ⟨u,u₀,u₁⟩
  let s : Path (representative a) (representative b) := ⟨v,v₀,v₁⟩
  exact descend p q (r.map (proj _).continuous) (s.map (proj _).continuous) hu hv
    ((SimplyConnectedSpace.paths_homotopic r s).map (proj _))

theorem generators (n : ℕ) (hn : 0 < n) :
    Nat.card (Minimal.Index (rationalForms (Lines (Unit ⊕ Fin n)))) = 2 ∧
    ∀ i, finrank ℚ (Minimal.generators (rationalForms (Lines (Unit ⊕ Fin n))) i).V =
      if i+2=2 ∨ i+2=2*n+1 then 1 else 0 := by
  have := simply_connected n hn
  have p := powers ℚ n hn
  refine ⟨p.exactly_two (by decide),fun i => ?_⟩
  rw [(p.count (by decide) i).2,show (n+1)*2-1=2*n+1 by omega]

end Monodromy.Projective.PU.Hopf
