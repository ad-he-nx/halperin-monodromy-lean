module

public import ArbitraryMonodromy.Diagonal

@[expose] public section

/-! The diagonal automorphisms in a homogeneous basis are cut out by
binomial equations indexed by the nonzero structure constants. -/

noncomputable section
namespace Monodromy.Torus
open Module Transfer Zariski
universe u v w z b
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {G : Type w} [Group G] {ι : Type b} [Fintype ι]
    (P : GradedAction k G A) (B : Basis ι k A)

variable {V : ℤ → Submodule k A} {δ : ι → ℤ}

def scale (a : ι → kˣ) : End k A := B.constr k fun i => (a i : k) • B i

omit [Fintype ι] in
lemma scale_apply (a : ι → kˣ) (i : ι) : scale B a (B i) = (a i : k) • B i :=
  B.constr_basis _ _ _

omit [Fintype ι] in
lemma scale_comp (a b : ι → kˣ) : (scale B a).comp (scale B b) = scale B (a*b) := by
  apply B.ext
  intro i
  rw [LinearMap.comp_apply,scale_apply,map_smul,scale_apply,scale_apply,Pi.mul_apply,
    Units.val_mul,smul_smul,mul_comm]

omit [Fintype ι] in
lemma scale_one : scale B (1 : ι → kˣ) = LinearMap.id := by
  apply B.ext
  intro i
  rw [scale_apply,Pi.one_apply,Units.val_one,one_smul,LinearMap.id_apply]

omit [Fintype ι] in
lemma scale_coord (a : ι → kˣ) (i : ι) (x : A) :
    B.coord i (scale B a x) = (a i : k) * B.coord i x := by
  classical
  have he : (B.coord i).comp (scale B a) = (a i : k) • B.coord i := by
    apply B.ext
    intro j
    rw [LinearMap.comp_apply,scale_apply,map_smul,LinearMap.smul_apply,
      Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split
    · subst j; rfl
    · simp
  exact DFunLike.congr_fun he x

def respects (a : ι → kˣ) : Prop :=
  ∀ i j t, B.coord t (B i * B j) ≠ 0 → a t = a i * a j

omit [Fintype ι] in
lemma respects_of_scale {a : ι → kˣ} (hm : ∀ x y, scale B a (x*y) = scale B a x * scale B a y) :
    respects B a := by
  intro i j t h
  have he := congrArg (B.coord t) (hm (B i) (B j))
  rw [scale_coord,scale_apply,scale_apply,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc] at he
  exact Units.ext (mul_right_cancel₀ h he)

omit [Fintype ι] in
lemma respects_inv {a : ι → kˣ} (h : respects B a) : respects B a⁻¹ := by
  intro i j t ht
  simp only [Pi.inv_apply,h i j t ht,mul_inv]

lemma preserves_scale {a : ι → kˣ} (ad : Adapted B δ V) (h : respects B a) :
    Preserves V (scale B a) := by
  constructor
  · have eq : (LinearMap.mul k A).compr₂ (scale B a) =
        (LinearMap.mul k A).compl₁₂ (scale B a) (scale B a) := by
      apply B.ext
      intro i
      apply B.ext
      intro j
      apply B.equivFun.injective
      funext t
      change B.coord t (scale B a (B i * B j)) = B.coord t (scale B a (B i) * scale B a (B j))
      rw [scale_coord,scale_apply,scale_apply,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
        smul_eq_mul,smul_eq_mul,← mul_assoc]
      by_cases he : B.coord t (B i * B j) = 0
      · rw [he,mul_zero,mul_zero]
      · rw [h i j t he,Units.val_mul]
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y
  · apply ad.shift
    intro i
    rw [scale_apply,sub_zero]
    exact Submodule.smul_mem _ _ (ad.self i)

def scaling {a : ι → kˣ} (ad : Adapted B δ V) (h : respects B a) : group V :=
  ⟨LinearEquiv.ofLinearMap (scale B a) (scale B a⁻¹)
    (by rw [scale_comp,mul_inv_cancel,scale_one]) (by rw [scale_comp,inv_mul_cancel,scale_one]),
    preserves_scale B ad h,preserves_scale B ad (respects_inv B h)⟩

lemma scaling_apply {a : ι → kˣ} (ad : Adapted B δ V) (h : respects B a) (i : ι) :
    (action V).rep (scaling B ad h) (B i) = (a i : k) • B i :=
  scale_apply _ _ _

end Monodromy.Torus
