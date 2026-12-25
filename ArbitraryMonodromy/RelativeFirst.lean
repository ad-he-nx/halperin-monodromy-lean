module

public import ArbitraryMonodromy.RelativeQuotient

@[expose] public section

/-! The exact product decomposition of the first page. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

open Filtered
variable {p : ℕ} (π : ContinuousMap Y X) {L : System k X}
    {x y z : (complex k π L).C} {t : ℤ}
local notation "A" => complex k π L

variable (L) (p : ℕ) (i : ℤ)
def restrictZ (s : Cell X p) : (A).Z 1 (p,i) →ₗ[k] relZ π L s (p+i) :=
  ((A).Z 1 (p,i)).subtype.codRestrict _ (fun x =>
    ⟨(memZ.mp x.property).1,(all_relZ (p := p) (i := i) (memZ.mp x.property).1).mp x.property s⟩)

def localClass (s : Cell X p) : (A).Z 1 (p,i) →ₗ[k] Relative π L s (p+i) :=
  (relN π L s (p+i)).mkQ.comp (restrictZ π L p i s)

lemma local_zero (s : Cell X p) (x : (A).Z 1 (p,i)) :
    localClass π L p i s x = 0 ↔ x.val ∈ relB π L s (p+i) :=
  Submodule.Quotient.mk_eq_zero (relN π L s (p+i)) (x := restrictZ π L p i s x)

def block (s : Cell X p) : (A).E 1 (p,i) →ₗ[k] Relative π L s (p+i) :=
  ((A).N 1 (p,i)).liftQ (localClass π L p i s) (by
    intro x hx
    exact (local_zero π L p i s x).mpr
      ((all_relB (p := p) (i := i) (memZ.mp x.property).1).mp hx s))

lemma block_cl (s : Cell X p) (x : (A).Z 1 (p,i)) :
    block π L p i s ((A).cl 1 _ x) = localClass π L p i s x := rfl

theorem block_surjective (u : ∀ s : Cell X p, Relative π L s (p+i)) :
    ∃ x : (A).E 1 (p,i), ∀ s, block π L p i s x = u s := by
  choose a ha using fun s => Submodule.Quotient.mk_surjective _ (u s)
  obtain ⟨z,hz,h⟩ := glue π (fun s => (a s).val) fun s => (a s).property.1
  have cycle : z ∈ (A).Z 1 (p,i) := by
    apply (all_relZ hz).mpr
    intro s
    have d := vanish_d (h s)
    rw [map_sub] at d
    simpa only [sub_add_cancel] using (vanishing π s L).add_mem d (a s).property.2
  refine ⟨(A).cl 1 _ ⟨z,cycle⟩,fun s => ?_⟩
  rw [← ha s]
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.mem_sup_left (h s)

/-- E₁ in any bidegree is the product of the relative groups over
the nondegenerate base simplices. No local triviality is used. -/
def firstEquiv :
    (A).E 1 (p,i) ≃ₗ[k] ∀ s : Cell X p, Relative π L s (p+i) := by
  refine LinearEquiv.ofBijective (LinearMap.pi (block π L p i)) ⟨?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := Filtered.repr x
    apply (cl_zero z).mpr
    exact (all_relB (p := p) (i := i) (memZ.mp z.property).1).mpr
      fun s => (local_zero π L p i s z).mp (congrFun hx s)
  · intro y
    obtain ⟨x,h⟩ := block_surjective π L p i y
    exact ⟨x,funext h⟩

end Monodromy.Singular
