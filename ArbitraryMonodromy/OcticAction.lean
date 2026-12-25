module

public import ArbitraryMonodromy.OcticFrame

@[expose] public section

/-! The commuting torus automorphism induces the Pell matrix on the invariant forms. -/

noncomputable section
namespace Monodromy.Singular.Octic.Forms
open Fib Pell Pell.Exterior

lemma inv0 : mapH ℚ rot.symm.toContinuousMap 1 (x 0) = -x 3 := by
  have e : rot.toContinuousMap.comp rot.symm.toContinuousMap = ContinuousMap.id T :=
    ContinuousMap.ext fun a => rot.apply_symm_apply a
  have he := congrArg (mapH ℚ rot.symm.toContinuousMap 1) rot3
  rw [map_neg,R,Torus.map_comp,e,mapH,induce_id,LinearMap.id_apply] at he
  exact neg_eq_iff_eq_neg.mp he.symm

lemma unit0 : D 1 (x 0) = x 0 + x 1 + -(x 3) := by rw [unit_x,rot0,inv0]
lemma unit1 : D 1 (x 1) = x 1 + x 2 + x 0 := by rw [unit_x,rot1,rot_inv 1 0 rot0]
lemma unit2 : D 1 (x 2) = x 2 + x 3 + x 1 := by rw [unit_x,rot2,rot_inv 2 1 rot1]
lemma unit3 : D 1 (x 3) = x 3 + -(x 0) + x 2 := by rw [unit_x,rot3,rot_inv 3 2 rot2]

def send (f : C(T,T)) (i : Fin 4) := single 1 (mapH ℚ f 1 (x i))

lemma send_pair (f : C(T,T)) (i j : Fin 4) :
    single 2 (mapH ℚ f 2 (pair i j)) = send f i * send f j := by
  rw [send,send,single_mul]
  exact congrArg (single 2) (mapH_cup f (x i) (x j))

lemma send_A (f : C(T,T)) :
    single 2 (mapH ℚ f 2 A) = α (send f 0) (send f 1) (send f 2) (send f 3) := by
  simp only [A,map_add,send_pair,α]
lemma send_B (f : C(T,T)) :
    single 2 (mapH ℚ f 2 B) = β (send f 0) (send f 1) (send f 2) (send f 3) := by
  simp only [B,map_smul,map_add,send_pair,β]

lemma rotA : R 2 A = A := by
  apply exact₁
  rw [R,send_A,single_A]
  change α (single 1 (R 1 (x 0))) (single 1 (R 1 (x 1))) (single 1 (R 1 (x 2)))
    (single 1 (R 1 (x 3))) = _
  rw [rot0,rot1,rot2,rot3,map_neg]
  exact frame.rot₁

lemma rotB : R 2 B = B := by
  apply exact₁
  rw [R,send_B,single_B]
  change β (single 1 (R 1 (x 0))) (single 1 (R 1 (x 1))) (single 1 (R 1 (x 2)))
    (single 1 (R 1 (x 3))) = _
  rw [rot0,rot1,rot2,rot3,map_neg]
  exact frame.rot₂

lemma unitA : D 2 A = (3:ℚ) • A + (2:ℚ) • B := by
  apply exact₁
  rw [D,send_A,map_add,map_smul,map_smul,single_A,single_B]
  change α (single 1 (D 1 (x 0))) (single 1 (D 1 (x 1))) (single 1 (D 1 (x 2)))
    (single 1 (D 1 (x 3))) = _
  rw [unit0,unit1,unit2,unit3]
  simp only [map_add,map_neg]
  exact frame.unit₁

lemma unitB : D 2 B = (4:ℚ) • A + (3:ℚ) • B := by
  apply exact₁
  rw [D,send_B,map_add,map_smul,map_smul,single_A,single_B]
  change β (single 1 (D 1 (x 0))) (single 1 (D 1 (x 1))) (single 1 (D 1 (x 2)))
    (single 1 (D 1 (x 3))) = _
  rw [unit0,unit1,unit2,unit3]
  simp only [map_add,map_neg]
  exact frame.unit₂

end Monodromy.Singular.Octic.Forms

