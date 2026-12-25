module

public import ArbitraryMonodromy.Semisimple
public import ArbitraryMonodromy.Projectors

@[expose] public section

/-! Any nonzero weight of the adjoint action would give a nilpotent
derivation. Thus all the degree-zero derivations commute. -/

noncomputable section
namespace Monodromy.Torus
open Module Module.End Transfer
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    {V : ℤ → Submodule k A} {D T : End k A}

def bracket (D : End k A) : End k (End k A) where
  toFun T := D*T - T*D
  map_add' := by intro f g; rw [mul_add, add_mul]; abel
  map_smul' := by intro c f; rw [mul_smul_comm, smul_mul_assoc, smul_sub]; rfl

lemma bracket_apply (D T : End k A) (x : A) :
    bracket D T x = D (T x) - T (D x) := rfl

lemma bracket_mem (hD : D ∈ tangent V) (hT : T ∈ tangent V) :
    bracket D T ∈ tangent V := by
  refine ⟨fun d x hx => (V d).sub_mem (hD.1 _ _ (hT.1 _ _ hx)) (hT.1 _ _ (hD.1 _ _ hx)), ?_⟩
  intro x y
  simp only [bracket_apply,hD.2,hT.2,map_add,sub_mul,mul_sub]
  abel

lemma bracket_shift {α β : k} (hT : T ∈ (bracket D).maxGenEigenspace α)
    {x : A} (hx : x ∈ D.maxGenEigenspace β) :
    T x ∈ D.maxGenEigenspace (α+β) := by
  apply eigen_product (bracket D) D D (LinearMap.id : End k (End k A)) _ hT hx
  intro f y
  change D (f y) = bracket D f y + f (D y)
  rw [bracket_apply, sub_add_cancel]

variable [CharZero k] [IsAlgClosed k]

lemma bracket_zero (H : WeightedCI V) (hD : D ∈ tangent V) {α : k}
    (hT : T ∈ tangent V ⊓ (bracket D).maxGenEigenspace α) : bracket D T = 0 := by
  have := H.finite
  have ss := semisimple H hD
  by_cases ha : α = 0
  · subst α
    apply LinearMap.ext
    intro x
    refine on_generators D (p := fun x => bracket D T x = 0) ?_ (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, zero_add]) x
    intro β x hx
    have hy := bracket_shift hT.2 hx
    rw [zero_add, ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, mem_eigenspace_iff] at hy
    rw [ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, mem_eigenspace_iff] at hx
    rw [bracket_apply,hy,hx,map_smul,sub_self]
  · have hn := nil_of_shift (T := T) ss ha (fun _ _ => bracket_shift hT.2)
    rw [vanish H hT.1 hn, map_zero]

theorem commute (H : WeightedCI V) (hD : D ∈ tangent V) (hT : T ∈ tangent V) : Commute D T := by
  have := H.finite
  have eq : tangent V = ⨆ α, tangent V ⊓ (bracket D).maxGenEigenspace α :=
    Submodule.eq_iSup_inf_genEigenspace ⊤ (fun _ => bracket_mem hD)
      (iSup_maxGenEigenspace_eq_top _)
  rw [eq] at hT
  have e : bracket D T = 0 :=
    Submodule.iSup_induction (motive := fun T => bracket D T = 0) _ hT
      (fun _ _ => bracket_zero H hD) (map_zero _)
      (fun x y hx hy => by rw [map_add, hx, hy, zero_add])
  exact sub_eq_zero.mp e

def common (V : ℤ → Submodule k A) : Set A :=
  {x | ∀ D ∈ tangent V, ∃ a : k, D x = a • x}

theorem spanning (H : WeightedCI V) : Submodule.span k (common V) = ⊤ := by
  have := H.finite
  let f : tangent V → End k A := Subtype.val
  have E := iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute f
    (fun i j _ => commute H i.property j.property) (fun _ => iSup_maxGenEigenspace_eq_top _)
  refine top_unique (E ▸ ?_)
  refine iSup_le fun χ => ?_
  intro x hx
  apply Submodule.subset_span
  intro D hD
  let d : tangent V := ⟨D,hD⟩
  have he : x ∈ D.maxGenEigenspace (χ d) := ((Submodule.mem_iInf _).mp hx) d
  rw [(semisimple H hD).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    mem_eigenspace_iff] at he
  exact ⟨_,he⟩

end Monodromy.Torus
