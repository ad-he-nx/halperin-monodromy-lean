module

public import ArbitraryMonodromy.ScalarLimit

@[expose] public section

/-!
Coordinate transfer of vectors and linear or bilinear maps. An identity
of maps requires finitely many tests, even when A has infinitely many
automorphisms. The finite set can depend on the identity being tested.
-/

noncomputable section
namespace Monodromy.Transfer
open Module Filter
universe u v w z a b
variable {k : Type u} [Field k] {ι : Type v} {l : Filter ι}
    {L : ι → Type w} [∀ i, Field (L i)] {S : Scalars k l L}
    {A : Type a} [CommRing A] [Algebra k A]
    {B : ι → Type b} [∀ i, CommRing (B i)] [∀ i, Algebra (L i) (B i)]
    {β : Type z} [Fintype β]

structure Frame (S : Scalars k l L) (A : Type a) [CommRing A] [Algebra k A]
    (B : ι → Type b) [∀ i, CommRing (B i)] [∀ i, Algebra (L i) (B i)]
    (β : Type z) where
  src : Basis β k A
  tgt : ∀ i, Basis β (L i) (B i)

namespace Frame
variable (M : Frame S A B β)
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

def red (i : ι) (x : A) : B i :=
  (M.tgt i).equivFun.symm fun j => S.send i (M.src.equivFun x j)

@[simp] lemma coord (i : ι) (x : A) (j : β) :
    (M.tgt i).equivFun (M.red i x) j = S.send i (M.src.equivFun x j) := by
  rw [red, LinearEquiv.apply_symm_apply]

@[simp] lemma basis (i : ι) (j : β) : M.red i (M.src j) = M.tgt i j := by
  classical
  apply (M.tgt i).equivFun.injective
  funext a
  rw [coord, Basis.equivFun_self, Basis.equivFun_self]
  split <;> simp only [S.one, S.zero]

@[simp] lemma red_zero (i : ι) : M.red i 0 = 0 := by
  apply (M.tgt i).equivFun.injective
  funext a
  rw [coord, map_zero, map_zero, Pi.zero_apply, Pi.zero_apply, S.zero]

lemma red_add (x y : A) : ∀ᶠ i in l, M.red i (x+y) = M.red i x + M.red i y := by
  filter_upwards [eventually_all.mpr fun j =>
    S.add (M.src.equivFun x j) (M.src.equivFun y j)] with i hi
  apply (M.tgt i).equivFun.injective
  funext j
  rw [map_add, Pi.add_apply, coord, coord, coord, map_add, Pi.add_apply, hi]

lemma red_smul (c : k) (x : A) : ∀ᶠ i in l, M.red i (c • x) = S.send i c • M.red i x := by
  filter_upwards [eventually_all.mpr fun j => S.mul c (M.src.equivFun x j)] with i hi
  apply (M.tgt i).equivFun.injective
  funext j
  rw [map_smul, Pi.smul_apply, coord, coord, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hi]

lemma red_sub (x y : A) : ∀ᶠ i in l, M.red i (x-y) = M.red i x - M.red i y := by
  filter_upwards [M.red_add (x-y) y] with i hi
  rw [sub_add_cancel] at hi
  exact eq_sub_iff_add_eq.mpr hi.symm

lemma red_sum (f : β → A) (s : Finset β) :
    ∀ᶠ i in l, M.red i (∑ j ∈ s, f j) = ∑ j ∈ s, M.red i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    filter_upwards [ih, M.red_add (f j) (∑ a ∈ s, f a)] with i h e
    rw [Finset.sum_insert hj, Finset.sum_insert hj, e, h]

def lin (i : ι) (f : End₀) : B i →ₗ[L i] B i :=
  (M.tgt i).constr (L i) fun j => M.red i (f (M.src j))

def bil (i : ι) (f : Bil₀) : B i →ₗ[L i] B i →ₗ[L i] B i :=
  (M.tgt i).constr (L i) fun j => M.lin i (f (M.src j))

lemma expand (f : End₀) (x : A) : ∀ᶠ i in l,
    M.red i (f x) = ∑ j, S.send i (M.src.repr x j) • M.red i (f (M.src j)) := by
  have E : f x = ∑ j, M.src.repr x j • f (M.src j) := by
    conv => lhs; rw [← M.src.sum_repr x, map_sum]
    simp only [map_smul]
  rw [E]
  filter_upwards [M.red_sum (fun j => M.src.repr x j • f (M.src j)) Finset.univ,
    eventually_all.mpr fun j => M.red_smul (M.src.repr x j) (f (M.src j))] with i h g
  simp only [h, g]

lemma lin_red (f : End₀) (x : A) :
    ∀ᶠ i in l, M.lin i f (M.red i x) = M.red i (f x) := by
  filter_upwards [M.expand f x] with i hi
  rw [hi]
  simp only [red, Basis.equivFun_symm_apply, Basis.equivFun_apply, map_sum, map_smul, lin,
    Basis.constr_basis]

lemma bil_red (f : Bil₀) (x y : A) :
    ∀ᶠ i in l, M.bil i f (M.red i x) (M.red i y) = M.red i (f x y) := by
  filter_upwards [M.expand (f.flip y) x, eventually_all.mpr fun j =>
    M.lin_red (f (M.src j)) y] with i hi h
  change M.red i (f x y) = ∑ j, S.send i (M.src.repr x j) • M.red i (f (M.src j) y) at hi
  rw [hi]
  have e : M.red i x = ∑ j, S.send i (M.src.repr x j) • M.tgt i j :=
    (M.tgt i).equivFun_symm_apply _
  simp only [e, bil, map_sum, map_smul, Basis.constr_basis, LinearMap.sum_apply,
    LinearMap.smul_apply, h]

lemma eq_lin {f g : ∀ i, B i →ₗ[L i] B i}
    (h : ∀ x : A, ∀ᶠ i in l, f i (M.red i x) = g i (M.red i x)) :
    ∀ᶠ i in l, f i = g i := by
  filter_upwards [eventually_all.mpr fun j => h (M.src j)] with i hi
  exact (M.tgt i).ext fun j => by simpa using hi j

lemma eq_bil {f g : ∀ i, B i →ₗ[L i] B i →ₗ[L i] B i}
    (h : ∀ x y : A, ∀ᶠ i in l, f i (M.red i x) (M.red i y) = g i (M.red i x) (M.red i y)) :
    ∀ᶠ i in l, f i = g i := by
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun a => h (M.src j) (M.src a)]
    with i hi
  exact (M.tgt i).ext fun j => (M.tgt i).ext fun a => by simpa using hi j a

end Frame
end Monodromy.Transfer
