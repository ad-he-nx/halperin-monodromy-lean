module

public import ArbitraryMonodromy.Transport

@[expose] public section

/-!
Descend the simultaneous equivariant retractions on finite models.
Linearity and equivariance are proved one identity at a time. In particular
the stage after which an identity holds is allowed to depend on g.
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

variable {V : ℤ → Submodule k A} {W : ∀ i, ℤ → Submodule (L i) (B i)}
    {δ : β → ℤ}
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

variable (M : Frame S A B β) (r : S.Return) {s : ℤ} (p : ∀ i, Splitting (W i) s)

def returned (a : Bil₀) : End₀ where
  toFun x := M.back r fun i => (p i).proj (M.bil i a) (M.red i x)
  map_add' x y := by
    rw [← map_add]
    apply M.back_ext
    filter_upwards [M.red_add x y] with i h
    rw [h, map_add]
    rfl
  map_smul' c x := by
    simp only [RingHom.id_apply, ← M.back_smul]
    apply M.back_ext
    filter_upwards [M.red_smul c x] with i h
    rw [h, map_smul]

def project : (A →ₗ[k] A →ₗ[k] A) →ₗ[k] (A →ₗ[k] A) where
  toFun := returned M r p
  map_add' a b := by
    ext x
    change M.back r _ = M.back r _ + M.back r _
    rw [← map_add]
    apply M.back_ext
    filter_upwards [M.bil_add a b] with i h
    rw [h, map_add, LinearMap.add_apply]
    rfl
  map_smul' c a := by
    ext x
    change M.back r _ = c • M.back r _
    rw [← M.back_smul]
    apply M.back_ext
    filter_upwards [M.bil_smul c a] with i h
    rw [h, map_smul, LinearMap.smul_apply]

lemma project_apply (a : Bil₀) (x : A) :
    project M r p a x = M.back r (fun i => (p i).proj (M.bil i a) (M.red i x)) := rfl

include r p in
theorem descend (C : Compatible M δ V W) : Nonempty (Splitting V s) := by
  refine ⟨⟨project M r p, ?_, ?_, ?_⟩⟩
  · intro a d x hx
    rw [project_apply]
    exact C.back r (Eventually.of_forall fun i => (p i).shift _ d _ (C.red hx i))
  · intro f hf
    apply LinearMap.ext
    intro x
    rw [project_apply]
    conv => rhs; rw [← M.back_red r (f x)]
    apply M.back_ext
    filter_upwards [C.bil_defect f, M.lin_red f x] with i h hx
    rw [h, (p i).inverse _ (C.lin hf i), hx]
  · intro g h e a x
    rw [project_apply, project_apply, ← M.back_lin]
    apply M.back_ext
    filter_upwards [C.pair e, M.bil_conj g h a, M.lin_red h x] with i hg ha hx
    rw [ha, (p i).equiv _ _ hg, hx]

theorem transfer [l.NeBot] (C : Compatible M δ V W)
    (existsP : ∀ i, Nonempty (Splitting (W i) s)) : Nonempty (Splitting V s) := by
  obtain ⟨r⟩ := S.has_return
  exact descend M r (fun i => (existsP i).some) C

end Monodromy.Transfer
