module

public import ArbitraryMonodromy.SingularOcticMap
public import ArbitraryMonodromy.PellExterior
public import ArbitraryMonodromy.FilteredTorusGen
public import ArbitraryMonodromy.DescendTotalRing

@[expose] public section

/-! The two invariant forms on the four-torus and their intersection products. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

abbrev x (i : Fin 4) : H ℚ T 1 := Torus.gen ℚ i
abbrev y (i : Fin 4) : Total ℚ T := single 1 (x i)
def pair (i j : Fin 4) := cupH (x i) (x j)
def A := pair 0 1 + pair 0 3 + pair 1 2 + pair 2 3
def B := (2:ℚ) • (pair 0 2 + pair 1 3)
def vol := cupH (pair 0 1) (pair 2 3)
def W := (4:ℚ) • vol

lemma exact₁ {n : ℕ} : Function.Injective (single (k := ℚ) (Y := T) n) :=
  DirectSum.of_injective _

lemma xy (i : Fin 4) : y i * y i = 0 := by
  rw [y,single_mul,Torus.gen_square,map_zero]

lemma anti (i j : Fin 4) : y i * y j = -(y j * y i) := by
  rw [y,y,single_mul,single_mul,Torus.anti ℚ i j,map_neg]

lemma frame : Frame (y 0) (y 1) (y 2) (y 3) :=
  ⟨xy _,xy _,xy _,xy _,anti _ _,anti _ _,anti _ _,anti _ _,anti _ _,anti _ _⟩

lemma single_pair (i j : Fin 4) : single 2 (pair i j) = y i * y j :=
  (single_mul _ _).symm

lemma single_A : single 2 A = α (y 0) (y 1) (y 2) (y 3) := by
  simp only [A,map_add,single_pair,α]
lemma single_B : single 2 B = β (y 0) (y 1) (y 2) (y 3) := by
  simp only [B,map_smul,map_add,single_pair,β]
lemma single_W : single 4 W = ω (y 0) (y 1) (y 2) (y 3) := by
  rw [W,vol,map_smul,ω,← single_pair,← single_pair,single_mul]

lemma AA : cupH A A = W := by
  apply exact₁
  rw [← single_mul A A,single_A,single_W,frame.square₁]

lemma BB : cupH B B = (-2:ℚ) • W := by
  apply exact₁
  rw [← single_mul B B,single_B,map_smul,single_W,frame.square₂]

lemma AB : cupH A B = 0 := by
  apply exact₁
  rw [← single_mul A B,single_A,single_B,frame.ortho,map_zero]

lemma BA : cupH B A = 0 := by
  apply exact₁
  rw [← single_mul B A,single_A,single_B,frame.ortho',map_zero]

def R (n : ℕ) := mapH ℚ rot.toContinuousMap n
def D (n : ℕ) := mapH ℚ unit.toContinuousMap n

lemma rot0 : R 1 (x 0) = x 1 := by rw [R,x,Torus.gen,Torus.map_comp]; rfl
lemma rot1 : R 1 (x 1) = x 2 := by rw [R,x,Torus.gen,Torus.map_comp]; rfl
lemma rot2 : R 1 (x 2) = x 3 := by rw [R,x,Torus.gen,Torus.map_comp]; rfl
lemma rot3 : R 1 (x 3) = -x 0 := by
  have := Torus.connected 4
  rw [R,x,Torus.gen,Torus.map_comp]
  exact Scalar.neg_pull (Torus.coord 0) (x := (0:T)) rfl (Torus.root ℚ)

lemma rot_inv (i j : Fin 4) (h : R 1 (x j) = x i) :
    mapH ℚ rot.symm.toContinuousMap 1 (x i) = x j := by
  rw [← h,R,Torus.map_comp]
  have e : rot.toContinuousMap.comp rot.symm.toContinuousMap = ContinuousMap.id T :=
    ContinuousMap.ext fun a => rot.apply_symm_apply a
  rw [e,mapH,induce_id,LinearMap.id_apply]

lemma unit_x (i : Fin 4) :
    D 1 (x i) = x i + R 1 (x i) + mapH ℚ rot.symm.toContinuousMap 1 (x i) := by
  have := Torus.connected 4
  let c : C(T, MappingTorus.Base) := Torus.coord i
  have h : c.comp unit.toContinuousMap = c + c.comp rot.toContinuousMap +
      c.comp rot.symm.toContinuousMap := by ext a; rfl
  change mapH ℚ unit.toContinuousMap 1 (mapH ℚ c 1 (Torus.root ℚ)) = _
  rw [Torus.map_comp,h,Scalar.sum_pull _ _ (x := (0:T)) _ _,Scalar.sum_pull _ _ (x := (0:T)) _ _]
  · simp only [Torus.map_comp,R,x,Torus.gen,c]
  all_goals
    have hz : rot (0:T) = 0 := by ext i; fin_cases i <;> simp [rot_apply]
    have hs : rot.symm (0:T) = 0 := rot.injective (by rw [rot.apply_symm_apply,hz])
    simp [c,Torus.coord,hz,hs]

end Monodromy.Singular.Octic.Forms

