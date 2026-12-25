module

public import ArbitraryMonodromy.Parametrize
public import ArbitraryMonodromy.ConnectedImage

@[expose] public section

/-! Regularity of the map from the split torus, and equality of its
image with the identity component. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {ι : Type b} [Fintype ι] {V : ℤ → Submodule k A} {δ : ι → ℤ}
    {B : Basis ι k A} (h : Diagonal (action V) B) (ad : Adapted B δ V)
    {J : Type z} (L : Basis J ℤ h.lattice)

namespace Diagonal
variable [Fintype J]

omit [Fintype ι] in
lemma point_monomial (a : h.lattice) (x : J → kˣ) :
    (h.point L x a).toMul = ∏ j, x j ^ (L.repr a j) := by
  conv => lhs; rw [← L.sum_repr a,map_sum]
  simp only [map_smul,point_basis,toMul_sum,toMul_zsmul,toMul_ofMul]

omit [Fintype ι] in
lemma point_regular (a : h.lattice) :
    (fun x => ((h.point L x a).toMul : k)) ∈ laurent k J := by
  have he : (fun x => ((h.point L x a).toMul : k)) =
      ∏ j, (fun x : J → kˣ => ((x j ^ L.repr a j : kˣ) : k)) := by
    funext x
    rw [point_monomial,Units.coe_prod,Finset.prod_apply]
  rw [he]
  exact (laurent k J).prod_mem fun j _ => laurent_zpow j _

omit [Fintype ι] [Fintype J] in
lemma point_inv (x : J → kˣ) (a : h.lattice) :
    h.point L x⁻¹ a = h.point L x (-a) := by
  have he : h.point L x⁻¹ = -h.point L x := by
    apply L.ext
    intro j
    rw [point_basis,LinearMap.neg_apply,point_basis,Pi.inv_apply]
    rfl
  rw [he,LinearMap.neg_apply,map_neg]

lemma entry_regular (f : (J → kˣ) → group V) (w : ι → h.lattice)
    (diag : ∀ t i, (action V).rep (f t) (B i) = ((h.point L t (w i)).toMul : k) • B i)
    (x : A) (l : Dual k A) :
    (fun t => l ((action V).rep (f t) x)) ∈ laurent k J := by
  have he : (fun t => l ((action V).rep (f t) x)) =
      ∑ i, (B.repr x i * l (B i)) • (fun t => ((h.point L t (w i)).toMul : k)) := by
    funext t
    conv => lhs; rw [← B.sum_repr x, map_sum,map_sum]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,diag,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact (laurent k J).sum_mem fun i _ => (laurent k J).smul_mem (h.point_regular L (w i)) _

theorem param_regular : Regular (action V).functions (h.param ad L) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x,l,rfl | rfl⟩ := hf
    · exact h.entry_regular L (h.param ad L) h.gen (h.param_apply ad L) x l
    · refine h.entry_regular L (fun t => (h.param ad L t)⁻¹) (fun i => -h.gen i) ?_ x l
      intro t i
      rw [← map_inv,h.param_apply,h.point_inv]
  | algebraMap a => exact (laurent k J).algebraMap_mem a
  | add _ _ _ _ hx hy => exact (laurent k J).add_mem hx hy
  | mul _ _ _ _ hx hy => exact (laurent k J).mul_mem hx hy

theorem param_image [Infinite k] : Set.range (h.param ad L) = origin (action V) := by
  let := Zariski.space (action V).functions
  apply Set.Subset.antisymm
  · have pc := connected _ _ (h.param_regular ad L)
    exact pc.subset_connectedComponent ⟨1,map_one _⟩
  · exact fun g hg => ⟨_,h.param_coords ad L ⟨g,hg⟩⟩

end Diagonal
end Monodromy.Torus
