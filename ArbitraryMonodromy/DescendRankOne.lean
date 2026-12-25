module

public import ArbitraryMonodromy.DescendMean

@[expose] public section

/-! A group of rational rank one admits a surjective difference
operator on its space of functions. Its periodic functions admit
an invariant mean because the quotient by the period is torsion. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open Finset
variable {G k : Type} [Group G] [Field k]

structure RankOne (G : Type) [Group G] where
  a : G
  free : Function.Injective (fun z : ℤ => a^z)
  comm : ∀ g h : G, g*h = h*g
  torsion : ∀ g : G, ∃ d : ℕ, 0 < d ∧ g^d ∈ Subgroup.zpowers a

namespace RankOne

def primitive (f : ℤ → k) (t : ℤ) :=
  (∑ i ∈ range t.toNat, f i) - ∑ i ∈ range (-t).toNat, f (-↑i-1)

lemma primitive_succ (f : ℤ → k) (t : ℤ) : primitive f (t+1) - primitive f t = f t := by
  by_cases h : 0 ≤ t
  · have h₁ : (t+1).toNat = t.toNat+1 := by omega
    have h₂ : (-t).toNat = 0 := by omega
    have h₃ : (-(t+1)).toNat = 0 := by omega
    simp only [primitive,h₁,h₂,h₃,sum_range_succ,Int.toNat_of_nonneg h,range_zero,sum_empty]
    abel
  · have h₁ : (-t).toNat = (-(t+1)).toNat+1 := by omega
    have h₂ : t.toNat = 0 := by omega
    have h₃ : (t+1).toNat = 0 := by omega
    have h₄ : -(↑(-(t+1)).toNat : ℤ)-1 = t := by omega
    simp only [primitive,h₁,h₂,h₃,range_zero,sum_empty,sum_range_succ,h₄]
    abel

variable (R : RankOne G)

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

omit [Field k] in
lemma periodic (f : G → k) (hf : ∀ x, f (R.a*x) = f x)
    (x y : G) (h : R.q x = R.q y) : f x = f y := by
  obtain ⟨i,rfl⟩ := R.related x y h
  have H : Function.Periodic (fun z : Additive G => f z.toMul) (Additive.ofMul R.a) :=
    fun z => by change f (z.toMul*R.a) = f z.toMul; rw [R.comm,hf]
  rw [R.comm]
  exact H.zsmul i (Additive.ofMul y)

lemma mean (k : Type) [Field k] [CharZero k] :
    ∃ r : (G → k) →ₗ[k] k, (∀ a, r (fun _ => a) = a) ∧
      ∀ (f : G → k), (∀ x, f (R.a*x) = f x) → ∀ g, r (fun x => f (x*g)) = r f := by
  have c (g h : R.Q) : g*h = h*g := by
    rw [←R.pick_eq g,←R.pick_eq h,←map_mul,←map_mul,R.comm]
  have t (g : R.Q) : ∃ d : ℕ, 0 < d ∧ g^d = 1 := by
    obtain ⟨d,hd,z,hz⟩ := R.torsion (R.pick g)
    refine ⟨d,hd,?_⟩
    rw [←R.pick_eq g,←map_pow,←hz,map_zpow,R.eq_one,one_zpow]
  let m := Mean.make k c t
  let r : (G → k) →ₗ[k] (R.Q → k) := LinearMap.pi fun i => LinearMap.proj (R.pick i)
  refine ⟨m.map.comp r,m.constant,fun f hf g => ?_⟩
  refine Eq.trans ?_ (m.shift (R.q g) (fun x => f (R.pick x)))
  apply congrArg m.map
  funext x
  exact R.periodic f hf (R.pick x * g) (R.pick (R.q g * x))
    (by rw [map_mul,R.pick_eq,R.pick_eq,c])

end RankOne
end Monodromy.Singular.LoopOps
