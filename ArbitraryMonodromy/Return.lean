module

public import ArbitraryMonodromy.Frame

@[expose] public section

/-! Applying the scalar retraction coordinate by coordinate gives an
additive map on the product of the models. It is compatible with every
fixed linear map. No compatibility with arbitrary products is asserted. -/

noncomputable section
namespace Monodromy.Transfer
open Module Filter
universe u v w z a b
variable {k : Type u} [Field k] {ι : Type v} {l : Filter ι}
    {L : ι → Type w} [∀ i, Field (L i)] {S : Scalars k l L}
    {A : Type a} [CommRing A] [Algebra k A]
    {B : ι → Type b} [∀ i, CommRing (B i)] [∀ i, Algebra (L i) (B i)]
    {β : Type z} [Fintype β]

namespace Frame
variable (M : Frame S A B β)
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

variable (r : S.Return)

def back : (∀ i, B i) →+ A where
  toFun x := M.src.equivFun.symm fun j => r.get (fun i => (M.tgt i).equivFun (x i) j)
  map_zero' := by
    have H : r.get (fun _ => 0) = 0 := map_zero r.get
    simp [H]
  map_add' x y := by
    apply M.src.equivFun.injective
    funext j
    simp only [map_add, Pi.add_apply, LinearEquiv.apply_symm_apply]
    exact map_add r.get (fun i => (M.tgt i).equivFun (x i) j)
      (fun i => (M.tgt i).equivFun (y i) j)

lemma back_coord (x : ∀ i, B i) (j : β) :
    M.src.equivFun (M.back r x) j = r.get (fun i => (M.tgt i).equivFun (x i) j) := by
  change M.src.equivFun (M.src.equivFun.symm _) j = _
  rw [LinearEquiv.apply_symm_apply]

lemma back_ext {x y : ∀ i, B i} (h : ∀ᶠ i in l, x i = y i) : M.back r x = M.back r y := by
  apply M.src.equivFun.injective
  funext j
  rw [M.back_coord, M.back_coord]
  apply r.agrees
  filter_upwards [h] with i hi
  rw [hi]

lemma back_smul (c : k) (x : ∀ i, B i) :
    M.back r (fun i => S.send i c • x i) = c • M.back r x := by
  apply M.src.equivFun.injective
  funext j
  rw [M.back_coord, map_smul, Pi.smul_apply, M.back_coord]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, r.scalar]

lemma back_red (x : A) : M.back r (fun i => M.red i x) = x := by
  apply M.src.equivFun.injective
  funext j
  rw [M.back_coord]
  simp only [coord, r.send_get]

lemma back_multiple (c : ∀ i, L i) (x : A) :
    M.back r (fun i => c i • M.red i x) = r.get c • x := by
  apply M.src.equivFun.injective
  funext j
  rw [M.back_coord, map_smul, Pi.smul_apply]
  simp only [map_smul, Pi.smul_apply, coord, smul_eq_mul]
  simp_rw [mul_comm _ (S.send _ _)]
  rw [r.scalar, mul_comm]

lemma back_sum (f : β → ∀ i, B i) :
    M.back r (fun i => ∑ j, f j i) = ∑ j, M.back r (f j) := by
  rw [← map_sum]
  congr 1
  funext i
  rw [Finset.sum_apply]

lemma back_lin (f : End₀) (x : ∀ i, B i) :
    M.back r (fun i => M.lin i f (x i)) = f (M.back r x) := by
  let c := fun j i => (M.tgt i).repr (x i) j
  have E : (fun i => M.lin i f (x i)) =
      (fun i => ∑ j, c j i • M.red i (f (M.src j))) := by
    funext i
    conv => lhs; rw [← (M.tgt i).sum_repr (x i), map_sum]
    simp only [map_smul, lin, Basis.constr_basis, c]
  rw [E, M.back_sum r (fun j i => c j i • M.red i (f (M.src j)))]
  conv => rhs; rw [← M.src.sum_repr (M.back r x), map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [M.back_multiple, map_smul]
  change _ = M.src.equivFun (M.back r x) j • _
  rw [M.back_coord]
  rfl

end Frame
end Monodromy.Transfer
