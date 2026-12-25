module

public import ArbitraryMonodromy.DescendRankOne

@[expose] public section

/-! The difference equation along an infinite cyclic subgroup. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open Finset
variable {G k : Type} [Group G] [Field k]

structure InfiniteShift (G : Type) [Group G] where
  a : G
  free : Function.Injective (fun z : ℤ => a^z)
  comm : ∀ g h : G, g*h = h*g

namespace InfiniteShift

open RankOne
variable (R : InfiniteShift G)

instance : (Subgroup.zpowers R.a).Normal where
  conj_mem n hn g := by rw [R.comm g,mul_inv_cancel_right];exact hn

abbrev Q := G ⧸ Subgroup.zpowers R.a

def q : G →* R.Q := QuotientGroup.mk' _

lemma eq_one : R.q R.a = 1 :=
  QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.mem_zpowers R.a)

def pick (x : R.Q) : G := (QuotientGroup.mk_surjective x).choose

lemma pick_eq (x : R.Q) : R.q (R.pick x) = x := (QuotientGroup.mk_surjective x).choose_spec

lemma related (x y : G) (h : R.q x = R.q y) : ∃ i : ℤ, x = R.a^i*y := by
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_iff_div_mem (N := Subgroup.zpowers R.a) (x := x) (y := y)).mp h)
  exact ⟨i,by rw [hi,div_mul_cancel]⟩

def num (x : G) : ℤ := (R.related x (R.pick (R.q x)) (R.pick_eq _).symm).choose

lemma num_spec (x : G) : x = R.a^(R.num x)*R.pick (R.q x) :=
  (R.related x (R.pick (R.q x)) (R.pick_eq _).symm).choose_spec

lemma num_succ (x : G) : R.num (R.a*x) = R.num x + 1 := by
  have e := R.num_spec (R.a*x)
  rw [map_mul,R.eq_one,one_mul] at e
  apply R.free
  apply mul_right_cancel (b := R.pick (R.q x))
  dsimp only
  rw [←e,add_comm,zpow_add,zpow_one,mul_assoc,←R.num_spec]

lemma solve (f : G → k) : ∃ u : G → k, ∀ x, u (R.a*x) - u x = f x := by
  let v : R.Q → ℤ → k := fun i z => f (R.a^z * R.pick i)
  refine ⟨fun x => primitive (v (R.q x)) (R.num x),fun x => ?_⟩
  dsimp only
  rw [map_mul,R.eq_one,one_mul,R.num_succ,primitive_succ]
  exact congrArg f (R.num_spec x).symm

end InfiniteShift
end Monodromy.Singular.LoopOps
