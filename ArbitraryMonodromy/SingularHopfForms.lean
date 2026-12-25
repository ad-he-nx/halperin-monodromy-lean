module

public import ArbitraryMonodromy.SingularHopfNatural
public import ArbitraryMonodromy.DescendCubeSphere
public import ArbitraryMonodromy.SingularPathForms
public import ArbitraryMonodromy.SingularGeneratorForms

@[expose] public section

/-! The Hopf invariant of a map into a simply connected space. Its
source only needs vanishing rational cohomology in the specified low
degrees. The invariant is natural for precomposition and depends
only on the homotopy class. -/

noncomputable section
namespace Monodromy.PL.Hopf
open Singular DGA DGA.Pairing
open scoped unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [SimplyConnectedSpace X] {n : ℕ}

def Vanishing (Y : Type) [TopologicalSpace Y] (n : ℕ) :=
  ∀ i, 0 < i → i < n+2 → Subsingleton (Singular.H ℚ Y i)

lemma low (h : Vanishing Y n) : Low (rationalForms Y) n := by
  intro i hi hj
  have := h i hi (by omega)
  exact (rational Y i).injective.subsingleton

lemma cylinder (h : Vanishing Y n) : Vanishing (I × Y) n := by
  intro i hi hj
  have := h i hi hj
  exact (homotopyEquiv (ModuleCat.of ℚ ℚ) (endpointEquiv Y 0) i).injective.subsingleton

def pull (f : C(Y,X)) : (minimalForms X).Hom (rationalForms Y) :=
  (DGA.pull Cylinder.cone f).comp (Minimal.projection _)

def operation (h : Vanishing Y n) (f : C(Y,X)) :
    (minimalForms X).Q (n+2) →ₗ[ℚ] Singular.H ℚ Y (n+2) :=
  (rational Y _).toLinearMap.comp (hopf (rational_connected X).unit_ne (low h) (pull f))

theorem natural (h : Vanishing Y n) (k : Vanishing Z n) (f : C(Y,X)) (g : C(Z,Y))
    (v : (minimalForms X).Q (n+2)) :
    mapH ℚ g _ (operation h f v) = operation k (f.comp g) v := by
  exact (rational_natural g (hopf (rational_connected X).unit_ne (low h) (pull f) v)).symm.trans
    (congrArg (rational Z _) (hopf_natural (rational_connected X).unit_ne (low h) (low k)
      (pull f) (pull (f.comp g)) (DGA.pull Cylinder.cone g) (fun _ _ => rfl) v))

theorem homotopic (h : Vanishing Y n) {f g : C(Y,X)} (e : f.Homotopic g) :
    operation h f = operation h g := by
  obtain ⟨H⟩ := e
  let j (t : I) := (endpointEquiv Y t).toFun
  have h₀ : H.toContinuousMap.comp (j 0) = f := ContinuousMap.ext H.map_zero_left
  have h₁ : H.toContinuousMap.comp (j 1) = g := ContinuousMap.ext H.map_one_left
  have he : (j 0).Homotopic (j 1) := ⟨⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩⟩
  apply LinearMap.ext
  intro v
  have a := natural (cylinder h) h H.toContinuousMap (j 0) v
  have b := natural (cylinder h) h H.toContinuousMap (j 1) v
  rw [h₀] at a
  rw [h₁] at b
  rw [← a,← b]
  exact LinearMap.congr_fun (induce_homotopic (ModuleCat.of ℚ ℚ) he _) _

theorem constant (h : Vanishing Y n) (x : X) (v : (minimalForms X).Q (n+2)) :
    operation h (ContinuousMap.const Y x) v = 0 := by
  have hu : Vanishing Unit n := by
    intro i hi _
    cases i with
    | zero => omega
    | succ i =>
      exact ⟨fun a b => (Fib.Contractible.positive a).trans (Fib.Contractible.positive b).symm⟩
  have e := natural hu h (ContinuousMap.const Unit x) (ContinuousMap.const Y ()) v
  rw [Fib.Contractible.positive (operation hu (ContinuousMap.const Unit x) v),map_zero] at e
  exact e.symm

lemma sphere_dimension (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+3))) = n+3 := by simp

lemma sphere_low (n : ℕ) : Vanishing (Sphere.S n) n := by
  intro i hi hj
  cases i with
  | zero => omega
  | succ i => exact Sphere.positive ℚ (n+1) (sphere_dimension n) i (by omega)

def orientation (n : ℕ) : Singular.H ℚ (Sphere.S n) (n+2) ≃ₗ[ℚ] ℚ :=
  Sphere.top ℚ (n+1) (sphere_dimension n)

end Monodromy.PL.Hopf
