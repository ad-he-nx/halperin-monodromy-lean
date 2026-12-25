module

public import ArbitraryMonodromy.FilteredTorusMV

@[expose] public section

/-! The Künneth decomposition for a torus, with the maps on both
summands given by pullback and cup product on singular cohomology. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}

def standardCircle : Base ≃ₜ Sphere.Shell ℂ := AddCircle.homeomorphCircle (T:=1) one_ne_zero

def angle (n : ℕ) : C(Space (n+1),Sphere.Shell ℂ) :=
  standardCircle.toContinuousMap.comp (coord 0)

def join (z : Sphere.Shell ℂ) (x : Space n) : Space (n+1) :=
  Fin.cons (standardCircle.symm z) x

lemma join_zero (z : Sphere.Shell ℂ) (x : Space n) :
    join z x 0 = standardCircle.symm z := by simp [join]

lemma join_succ (z : Sphere.Shell ℂ) (x : Space n) (i : Fin n) :
    join z x i.succ = x i := by simp [join]

def split (n : ℕ) : Split (angle n) (tail n) where
  put := ⟨fun p => join p.1 p.2,by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [join_zero]
      exact standardCircle.symm.continuous.comp continuous_fst
    · simp only [join_succ]
      exact (continuous_apply _).comp continuous_snd⟩
  base z x := by
    change standardCircle (join z x 0) = _
    rw [join_zero,standardCircle.apply_symm_apply]
  second z x := funext (join_succ z x)
  recover y := by
    funext i
    change join (standardCircle (y 0)) (tail n y) i = y i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [join_zero,standardCircle.symm_apply_apply]
    · exact join_succ _ _ _

def firstClass (k : Type) [Field k] : H k (Sphere.Shell ℂ) 1 :=
  MV.connecting (MV.acyclic k (Sphere.chart_open _) (Sphere.chart_open _)
    (Sphere.cover circlePoint)) 0 (separate.indicator k)

lemma firstClass_ne (k : Type) [Field k] : firstClass k ≠ 0 := by
  have := contractibleU
  have := contractibleV
  exact extra_generator_ne (A:=U) (B:=V) (Sphere.chart_open _) (Sphere.chart_open _)
    (Sphere.cover circlePoint) separate k

lemma rescale (k : Type) [Field k] :
    ∃ c : k, c ≠ 0 ∧ root k = c • mapH k standardCircle.toContinuousMap 1 (firstClass k) := by
  let e := (Circle.isoCircle k 1).trans (Circle.top k)
  have hc : e (firstClass k) ≠ 0 :=
    (map_ne_zero_iff e e.injective).mpr (firstClass_ne k)
  refine ⟨(e (firstClass k))⁻¹,inv_ne_zero hc,(Circle.top k).injective ?_⟩
  rw [root,LinearEquiv.apply_symm_apply,map_smul]
  exact (inv_mul_cancel₀ hc).symm

def multiply (k : Type) [Field k] (n i : ℕ) :
    H k (Space n) i →ₗ[k] H k (Space (n+1)) (i+1) :=
  (scalarProduct (show 1+i=i+1 by omega) (gen k (0 : Fin (n+1)))).comp (mapH k (tail n) i)

lemma multiply_apply (x : H k (Space n) i) :
    multiply k n i x = scalarProduct (show 1+i=i+1 by omega) (gen k 0) (mapH k (tail n) i x) := rfl

theorem bijective (k : Type) [Field k] (n i : ℕ) :
    Function.Bijective ((mapH k (tail n) (i+1)).coprod (multiply k n i)) := by
  have := contractibleU
  have := contractibleV
  let T := extra (A:=U) (B:=V) (Sphere.chart_open _) (Sphere.chart_open _)
    (Sphere.cover circlePoint) separate k (angle n) (tail n) i
  have ht := decomposition (A:=U) (B:=V) (Sphere.chart_open _) (Sphere.chart_open _)
    (Sphere.cover circlePoint) separate (split n) k i
  obtain ⟨c,hc,he⟩ := rescale k
  let f := fun y : H k (Space n) (i+1) × H k (Space n) i => (y.1,c • y.2)
  have hf : Function.Bijective f := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y => (y.1,c⁻¹ • y.2),?_,?_⟩
    · intro y
      exact Prod.ext rfl (inv_smul_smul₀ hc y.2)
    · intro y
      exact Prod.ext rfl (smul_inv_smul₀ hc y.2)
  have eq : ⇑((mapH k (tail n) (i+1)).coprod (multiply k n i)) =
      ((mapH k (tail n) (i+1)).coprod T) ∘ f := by
    funext y
    change _ + multiply k n i y.2 = _ + T (c • y.2)
    apply congrArg (mapH k (tail n) (i+1) y.1 + ·)
    rw [multiply_apply,gen,he,map_smul,map_comp,map_smul,LinearMap.smul_apply,map_smul]
    rw [show T y.2 = _ from extra_cup (A:=U) (B:=V) (Sphere.chart_open _)
      (Sphere.chart_open _) (Sphere.cover circlePoint) separate (angle n) (tail n) y.2]
    rfl
  rw [eq]
  exact ht.comp hf

def step (k : Type) [Field k] (n i : ℕ) :
    (H k (Space n) (i+1) × H k (Space n) i) ≃ₗ[k] H k (Space (n+1)) (i+1) :=
  LinearEquiv.ofBijective _ (bijective k n i)

lemma step_left (x : H k (Space n) (i+1)) :
    step k n i (x,0) = mapH k (tail n) (i+1) x := by
  change _ + multiply k n i 0 = _
  rw [map_zero,add_zero]
  rfl

lemma step_right (x : H k (Space n) i) :
    step k n i (0,x) = multiply k n i x := by
  change mapH k (tail n) (i+1) 0 + _ = _
  rw [map_zero,zero_add]
  rfl

end Monodromy.Singular.Torus
