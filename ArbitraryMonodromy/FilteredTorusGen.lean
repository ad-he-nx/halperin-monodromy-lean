module

public import ArbitraryMonodromy.FilteredSuspension
public import ArbitraryMonodromy.SumPullback

@[expose] public section

/-! The standard coordinate classes of the torus. Pullback along
addition in the circle yields anticommutation by squaring. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}

abbrev Space (n : ℕ) := Fin n → Base

abbrev idx (n i : ℕ) := {s : Finset (Fin n) // s.card = i}

theorem connected (n : ℕ) : PathConnectedSpace (Space n) := by
  have := Circle.connected
  infer_instance

def coord (i : Fin n) : C(Space n,Base) := ⟨fun x => x i,continuous_apply i⟩

def tail (n : ℕ) : C(Space (n+1),Space n) :=
  ⟨fun x i => x i.succ,continuous_pi fun i => continuous_apply i.succ⟩

def neg (n : ℕ) : C(Space n,Space n) := ⟨fun x => -x,continuous_neg⟩

def root (k : Type) [Field k] : H k Base 1 := (Circle.top k).symm 1

lemma root_ne (k : Type) [Field k] : root k ≠ 0 :=
  (map_ne_zero_iff (Circle.top k).symm (Circle.top k).symm.injective).mpr one_ne_zero

def gen (k : Type) [Field k] {n : ℕ} (i : Fin n) : H k (Space n) 1 :=
  mapH k (coord i) 1 (root k)

lemma map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x : H k Z i) :
    mapH k f i (mapH k g i x) = mapH k (g.comp f) i x :=
  (DFunLike.congr_fun (induce_comp (ModuleCat.of k k) g f i) x).symm

lemma gen_succ (k : Type) [Field k] (i : Fin n) :
    mapH k (tail n) 1 (gen k i) = gen k i.succ := by
  rw [gen,map_comp]
  rfl

lemma gen_neg (k : Type) [Field k] (i : Fin n) :
    mapH k (neg n) 1 (gen k i) = -gen k i := by
  have := connected n
  rw [gen,map_comp]
  exact Scalar.neg_pull (coord i) (x:=0) rfl (root k)

lemma root_square (k : Type) [Field k] : cupH (root k) (root k) = 0 :=
  (Circle.higher k 0).elim _ _

lemma gen_square (k : Type) [Field k] (i : Fin n) : cupH (gen k i) (gen k i) = 0 := by
  rw [gen,← mapH_cup,root_square,map_zero]

theorem anti (k : Type) [Field k] (i j : Fin n) :
    cupH (gen k i) (gen k j) = -cupH (gen k j) (gen k i) := by
  have := connected n
  have h : cupH (gen k i + gen k j) (gen k i + gen k j) = 0 := by
    have e : mapH k (coord i + coord j) 1 (root k) = gen k i + gen k j :=
      Scalar.sum_pull (coord i) (coord j) (x:=0) rfl rfl (root k)
    rw [← e,← mapH_cup,root_square,map_zero]
  simp only [map_add,LinearMap.add_apply,gen_square,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

end Monodromy.Singular.Torus
