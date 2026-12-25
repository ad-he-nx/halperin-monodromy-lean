module

public import ArbitraryMonodromy.FilteredTorusStep

@[expose] public section

/-! The sign action of inversion and vanishing above the dimension
of the torus. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}

lemma step_apply (x : H k (Space n) (i+1)) (y : H k (Space n) i) :
    step k n i (x,y) = mapH k (tail n) (i+1) x + multiply k n i y := rfl

theorem higher (k : Type) [Field k] (n i : ℕ) (hi : n < i) :
    Subsingleton (H k (Space n) i) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      have : ContractibleSpace (Space 0) := by infer_instance
      exact ⟨fun x y => (Contractible.positive x).trans (Contractible.positive y).symm⟩
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      have := ih (i+1) (by omega)
      have := ih i (by omega)
      exact (step k n i).surjective.subsingleton

lemma zero_action (k : Type) [Field k] (n : ℕ) (x : H k (Space n) 0) :
    mapH k (neg n) 0 x = x := by
  have := connected n
  obtain ⟨c,rfl⟩ := MV.connected_scalar x
  rw [map_smul,MV.map_one]

lemma pull_neg (x : H k (Space n) i) :
    mapH k (neg (n+1)) i (mapH k (tail n) i x) =
      mapH k (tail n) i (mapH k (neg n) i x) := by
  rw [map_comp,map_comp]
  rfl

theorem neg_action (k : Type) [Field k] (n i : ℕ) (x : H k (Space n) i) :
    mapH k (neg n) i x = (-1:k)^i • x := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rw [zero_action,pow_zero,one_smul]
    | succ i => exact (higher k 0 (i+1) (by omega)).elim _ _
  | succ n ih =>
    cases i with
    | zero => rw [zero_action,pow_zero,one_smul]
    | succ i =>
      obtain ⟨⟨a,b⟩,rfl⟩ := (step k n i).surjective x
      rw [step_apply,map_add,pull_neg,ih,map_smul,smul_add,multiply_apply,
        scalarProduct_map,gen_neg,pull_neg,ih,map_smul,map_neg,LinearMap.neg_apply,
        map_smul,pow_succ,mul_neg_one,neg_smul,neg_smul]

theorem finite (k : Type) [Field k] (n i : ℕ) :
    FiniteDimensional k (H k (Space n) i) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero =>
      have : ContractibleSpace (Space 0) := by infer_instance
      exact (MV.scalarIso k (Space 0)).finiteDimensional
    | succ i =>
      have := higher k 0 (i+1) (by omega)
      infer_instance
  | succ n ih =>
    cases i with
    | zero =>
      have := connected (n+1)
      exact Module.Finite.of_surjective
        ((LinearMap.id (R:=k) (M:=k)).smulRight (oneH k (Space (n+1)))) MV.connected_scalar
    | succ i =>
      have := ih i
      have := ih (i+1)
      exact (step k n i).finiteDimensional

theorem finrank (k : Type) [Field k] (n i : ℕ) :
    Module.finrank k (H k (Space n) i) = n.choose i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero =>
      have : ContractibleSpace (Space 0) := by infer_instance
      rw [← (MV.scalarIso k (Space 0)).finrank_eq,Module.finrank_self,Nat.choose_zero_right]
    | succ i =>
      have := higher k 0 (i+1) (by omega)
      rw [Module.finrank_zero_of_subsingleton,Nat.choose_zero_succ]
  | succ n ih =>
    cases i with
    | zero =>
      have := connected (n+1)
      let L := (LinearMap.id (R:=k) (M:=k)).smulRight (oneH k (Space (n+1)))
      have hb : Function.Bijective L :=
        ⟨Contractible.one_injective (Classical.arbitrary (Space (n+1))),MV.connected_scalar⟩
      rw [← (LinearEquiv.ofBijective L hb).finrank_eq,Module.finrank_self,Nat.choose_zero_right]
    | succ i =>
      have := finite k n i
      have := finite k n (i+1)
      rw [← (step k n i).finrank_eq,Module.finrank_prod,ih,ih,Nat.choose_succ_succ,add_comm]

end Monodromy.Singular.Torus
