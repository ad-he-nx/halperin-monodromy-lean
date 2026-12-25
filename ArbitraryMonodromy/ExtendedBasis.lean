module

public import ArbitraryMonodromy.ExtensionModel

@[expose] public section

/-! A ring map carrying a homogeneous basis to a basis over the larger
field identifies the graded algebra after tensoring. -/

noncomputable section
namespace Monodromy.Extension
open Transfer Descent Module TensorProduct
variable {k K A D : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] [CommRing D] [Algebra K D]
    {V : ℤ → Submodule k A} {W : ℤ → Submodule K D}
    {β : Type*} [Fintype β] {δ : β → ℤ} {B : Basis β k A} {C : Basis β K D}

def grading (K : Type*) [Field K] [Algebra k K] (V : ℤ → Submodule k A) :=
  fun d => (V d).baseChange K

omit [Fintype β] in
lemma adapted (K : Type*) [Field K] [Algebra k K] (ad : Adapted B δ V) :
    Adapted (B.baseChange K) δ (grading K V) := by
  intro d
  rw [grading,ad d,Submodule.baseChange_span,← Set.range_comp]
  simp only [Function.comp_def,TensorProduct.mk_apply,Basis.baseChange_apply]

lemma table (K : Type*) [Field K] [Algebra k K] (B : Basis β k A) :
    TableOver k (B.baseChange K) := by
  intro i j m
  refine ⟨B.repr (B i * B j) m,?_⟩
  change _ = (B.baseChange K).repr _ m
  rw [Basis.baseChange_apply,Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,Basis.baseChange_repr_tmul,Algebra.smul_def _ (1 : K),mul_one]

def change (B : Basis β k A) (C : Basis β K D) : K ⊗[k] A ≃ₗ[K] D :=
  (B.baseChange K).equiv C (Equiv.refl _)

omit [Fintype β] in
lemma on_basis (i : β) : change B C (B.baseChange K i) = C i := by
  rw [change,Basis.equiv_apply]; rfl

variable (f : A →+* D) (scalar : ∀ (c : k) x, f (c • x) = algebraMap k K c • f x)
    (basis : ∀ i, f (B i) = C i)

include scalar basis in
lemma on_unit_tensor (x : A) : change B C (1 ⊗ₜ[k] x) = f x := by
  conv => lhs; rw [← (B.baseChange K).sum_repr (1 ⊗ₜ[k] x)]
  conv => rhs; rw [← B.sum_repr x]
  simp only [map_sum,map_smul,on_basis,Basis.baseChange_repr_tmul,Algebra.smul_def _ (1 : K),
    mul_one,scalar,basis]

include scalar basis in
lemma multiplicative (x y : K ⊗[k] A) : change B C (x*y) = change B C x * change B C y := by
  have H (i j) : change B C (B.baseChange K i * B.baseChange K j) =
      change B C (B.baseChange K i) * change B C (B.baseChange K j) := by
    simp only [Basis.baseChange_apply,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
      on_unit_tensor f scalar basis,map_mul]
  rw [← (B.baseChange K).sum_repr x, ← (B.baseChange K).sum_repr y]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,map_smul,H]

include scalar basis in
theorem graded (src : Adapted B δ V) (tgt : Adapted C δ W) :
    Nonempty (GradedIso (grading K V) W) := by
  let L := change B C
  have e (d) : (grading K V d).map L.toLinearMap = W d := by
    rw [adapted K src d,tgt d,Submodule.map_span,← Set.range_comp]
    simp only [Function.comp_def,L,LinearEquiv.coe_toLinearMap,on_basis]
  refine ⟨⟨AlgEquiv.ofLinearEquiv L (multiplicative f scalar basis),fun d x => ?_⟩⟩
  change L x ∈ W d ↔ _
  rw [← e d]
  exact ⟨fun ⟨_,hy,he⟩ => L.injective he ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩

end Monodromy.Extension
