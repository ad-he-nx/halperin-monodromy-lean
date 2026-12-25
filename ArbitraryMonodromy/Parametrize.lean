module

public import ArbitraryMonodromy.Lattice
public import ArbitraryMonodromy.Scaling

@[expose] public section

/-! Any homomorphism from the lattice to the units defines a genuine
graded algebra automorphism. Evaluating at a point of the identity
component recovers that point. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {ι : Type b} [Fintype ι] {V : ℤ → Submodule k A} {δ : ι → ℤ}
    {B : Basis ι k A} (h : Diagonal (action V) B) (ad : Adapted B δ V)
    {J : Type z} (L : Basis J ℤ h.lattice)

omit [Fintype ι] in
lemma group_ext {g u : group V} (e : ∀ i, (action V).rep g (B i) = (action V).rep u (B i)) :
    g = u := by
  have he := B.ext e
  apply Subtype.ext
  exact LinearEquiv.ext (fun x => DFunLike.congr_fun he x)

namespace Diagonal

omit [Fintype ι] in
lemma gen_product (i j t : ι) (nz : B.coord t (B i * B j) ≠ 0) :
    h.gen t = h.gen i + h.gen j := by
  apply Subtype.ext
  apply Additive.ext
  funext g
  let a := fun i => (h.weight i).toMul g
  have he : scale B a = (action V).rep g.val := by
    apply B.ext
    intro i
    rw [scale_apply,h _ g.property]
    rfl
  have hm : ∀ x y, scale B a (x*y) = scale B a x * scale B a y := by
    rw [he]
    exact (action V).mul _
  exact respects_of_scale B hm i j t nz

omit [Fintype ι] in
lemma satisfies (f : h.lattice →ₗ[ℤ] Additive kˣ) :
    respects B (fun i => (f (h.gen i)).toMul) := by
  intro i j t ht
  dsimp only
  rw [h.gen_product i j t ht,map_add,toMul_add]

def realize (f : h.lattice →ₗ[ℤ] Additive kˣ) : group V :=
  scaling B ad (h.satisfies f)

lemma realize_apply (f : h.lattice →ₗ[ℤ] Additive kˣ) (i : ι) :
    (action V).rep (h.realize ad f) (B i) = ((f (h.gen i)).toMul : k) • B i :=
  scaling_apply _ _ _ _

lemma realize_eval (g : origin (action V)) :
    h.realize ad (h.evaluation g) = g.val := by
  apply group_ext (B := B)
  intro i
  rw [realize_apply,h _ g.property]
  rfl

lemma realize_injective : Function.Injective (h.realize ad) := by
  classical
  intro f g he
  apply LinearMap.ext_on_range h.spans
  intro i
  have eq := congrArg (fun u => B.coord i ((action V).rep u (B i))) he
  simp only [realize_apply,map_smul,Basis.coord_apply,Basis.repr_self,Finsupp.single_eq_same,
    smul_eq_mul,mul_one] at eq
  exact Additive.ext (Units.ext eq)

lemma realize_add (f g : h.lattice →ₗ[ℤ] Additive kˣ) :
    h.realize ad (f+g) = h.realize ad f * h.realize ad g := by
  apply group_ext (B := B)
  intro i
  rw [map_mul,mul_apply_eq_comp,realize_apply,realize_apply,map_smul,realize_apply,
    LinearMap.add_apply,toMul_add,Units.val_mul,smul_smul,mul_comm]

/-- Evaluate integer characters on a tuple of units. -/
def point (x : J → kˣ) : h.lattice →ₗ[ℤ] Additive kˣ := L.constr ℤ (fun j => Additive.ofMul (x j))

omit [Fintype ι] in
lemma point_basis (x : J → kˣ) (j : J) : h.point L x (L j) = Additive.ofMul (x j) := by
  rw [point,Basis.constr_basis]

omit [Fintype ι] in
lemma point_mul (x y : J → kˣ) : h.point L (x*y) = h.point L x + h.point L y := by
  apply L.ext
  intro j
  rw [LinearMap.add_apply,point_basis,point_basis,point_basis,Pi.mul_apply,ofMul_mul]

def param : (J → kˣ) →* group V :=
  MonoidHom.mk' (fun t => h.realize ad (h.point L t)) (fun x y => by rw [point_mul,realize_add])

lemma param_apply (x : J → kˣ) (i : ι) :
    (action V).rep (h.param ad L x) (B i) = ((h.point L x (h.gen i)).toMul : k) • B i :=
  h.realize_apply ad _ i

lemma param_injective : Function.Injective (h.param ad L) := by
  intro x y he
  have H : h.point L x = h.point L y := h.realize_injective ad he
  funext j
  apply Additive.ofMul.injective
  rw [← h.point_basis L x j, ← h.point_basis L y j,H]

def coordinates (g : origin (action V)) : J → kˣ := fun j => (L j).val.toMul g

lemma param_coords (g : origin (action V)) :
    h.param ad L (h.coordinates L g) = g.val := by
  have he : h.point L (h.coordinates L g) = h.evaluation g := by
    apply L.ext
    intro j
    rw [point_basis]
    rfl
  change h.realize ad _ = _
  rw [he,realize_eval]

end Diagonal
end Monodromy.Torus
