module

public import ArbitraryMonodromy.Average

@[expose] public section

/-! A finite quotient of a subgroup, of order invertible in the chosen
residue field. We average a function on representatives only when its
reduction descends to the quotient. -/

noncomputable section
namespace Monodromy.Spread
open Filter Module Transfer
universe u v
variable {k : Type u} [Field k] {G : Type v} [Group G] {t : Finset k}

lemma plus {x y : k} (hx : x ∈ R t) (hy : y ∈ R t) :
    scalar t (x+y) = scalar t x + scalar t y := by
  rw [scalar_of_mem hx, scalar_of_mem hy, scalar_of_mem ((R t).add_mem hx hy)]
  exact map_add (reduce t) ⟨x,hx⟩ ⟨y,hy⟩

lemma times {x y : k} (hx : x ∈ R t) (hy : y ∈ R t) :
    scalar t (x*y) = scalar t x * scalar t y := by
  rw [scalar_of_mem hx, scalar_of_mem hy, scalar_of_mem ((R t).mul_mem hx hy)]
  exact map_mul (reduce t) ⟨x,hx⟩ ⟨y,hy⟩

structure Sample (G : Type v) [Group G] (t : Finset k) where
  H : Subgroup G
  N : Subgroup H
  normal : N.Normal
  finite : Finite (H ⧸ N)
  order : (Nat.card (H ⧸ N) : K t) ≠ 0

namespace Sample
variable (S : Sample G t)

abbrev Q := S.H ⧸ S.N

structure Defined (S : Sample G t) (f : G → k) : Prop where
  mem : ∀ g : S.H, f g ∈ R t
  equal : ∀ g h : S.H, (g : S.Q) = (h : S.Q) → scalar t (f g) = scalar t (f h)

variable {S} {f g : G → k}

lemma Defined.add (hf : S.Defined f) (hg : S.Defined g) : S.Defined (f+g) := by
  refine ⟨fun x => (R t).add_mem (hf.mem x) (hg.mem x), ?_⟩
  intro x y he
  rw [Pi.add_apply, Pi.add_apply, plus (hf.mem x) (hg.mem x), plus (hf.mem y) (hg.mem y),
    hf.equal x y he, hg.equal x y he]

lemma Defined.mul (hf : S.Defined f) (hg : S.Defined g) : S.Defined (f*g) := by
  refine ⟨fun x => (R t).mul_mem (hf.mem x) (hg.mem x), ?_⟩
  intro x y he
  rw [Pi.mul_apply, Pi.mul_apply, times (hf.mem x) (hg.mem x), times (hf.mem y) (hg.mem y),
    hf.equal x y he, hg.equal x y he]

lemma Defined.inv (hf : S.Defined f) : S.Defined (fun g => f g⁻¹) := by
  have := S.normal
  exact ⟨fun g => hf.mem g⁻¹, fun g h e =>
    hf.equal g⁻¹ h⁻¹ (by rw [QuotientGroup.mk_inv, QuotientGroup.mk_inv, e])⟩

lemma const (S : Sample G t) {c : k} (hc : c ∈ R t) : S.Defined (fun _ => c) :=
  ⟨fun _ => hc, fun _ _ _ => rfl⟩

lemma Defined.sum {ι : Type*} (s : Finset ι) (f : ι → G → k)
    (h : ∀ i, S.Defined (f i)) : S.Defined (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact S.const (R t).zero_mem
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact (h x).add ih

variable (S)

def rep (q : S.Q) : S.H := (QuotientGroup.mk_surjective q).choose

lemma rep_eq (q : S.Q) : (S.rep q : S.Q) = q := (QuotientGroup.mk_surjective q).choose_spec

def avg (f : G → k) : K t :=
  let := S.finite
  let := Fintype.ofFinite S.Q
  (Nat.card S.Q : K t)⁻¹ * ∑ q : S.Q, scalar t (f (S.rep q))

lemma avg_const (a : k) : S.avg (fun _ => a) = scalar t a := by
  have := S.finite
  let := Fintype.ofFinite S.Q
  unfold avg
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul,
    inv_mul_cancel_left₀ S.order]

lemma avg_add (hf : S.Defined f) (hg : S.Defined g) : S.avg (f+g) = S.avg f + S.avg g := by
  have := S.finite
  let := Fintype.ofFinite S.Q
  unfold avg
  simp only [Pi.add_apply, fun x => plus (hf.mem x) (hg.mem x), Finset.sum_add_distrib, mul_add]

lemma avg_smul {a : k} (ha : a ∈ R t) (hf : S.Defined f) :
    S.avg (a • f) = scalar t a * S.avg f := by
  have := S.finite
  let := Fintype.ofFinite S.Q
  unfold avg
  simp only [Pi.smul_apply, smul_eq_mul, fun x => times ha (hf.mem x)]
  rw [mul_left_comm]
  apply congrArg ((Nat.card S.Q : K t)⁻¹ * ·)
  exact (Finset.mul_sum _ (fun q : S.Q => scalar t (f (S.rep q))) (scalar t a)).symm

lemma avg_left (hf : S.Defined f) (x : G) (hx : x ∈ S.H) :
    S.avg (fun g => f (x*g)) = S.avg f := by
  have := S.normal
  let y : S.H := ⟨x,hx⟩
  have := S.finite
  let := Fintype.ofFinite S.Q
  unfold avg
  dsimp only
  apply congrArg ((Nat.card S.Q : K t)⁻¹ * ·)
  apply Fintype.sum_equiv (Equiv.mulLeft (y : S.Q))
  intro q
  exact hf.equal (y * S.rep q) _ (by rw [QuotientGroup.mk_mul, rep_eq, rep_eq]; rfl)

end Sample
end Monodromy.Spread
