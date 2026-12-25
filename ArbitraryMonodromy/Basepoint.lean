module

public import ArbitraryMonodromy.LocalSystems

@[expose] public section

/-! Transport on the fibre cohomology algebra, and change of the index
category from representations to genuine local systems on a space. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]

structure Fibre (k : Type u) [Field k] (A : FundamentalGroupoid X → Type u)
    [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)] where
  map : ∀ {x y}, (x ⟶ y) → A x →ₐ[k] A y
  id : ∀ x, map (𝟙 x) = AlgHom.id k (A x)
  comp : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), map (f ≫ g) = (map g).comp (map f)
  grade : ∀ x, ℤ → Submodule k (A x)
  stable : ∀ {x y} (f : x ⟶ y) i a, a ∈ grade x i → map f a ∈ grade y i

abbrev Fibre.action (F : Fibre k A) : GradedAction k (FundamentalGroup X b) (A ⟨b⟩) where
  rep := {
    toFun g := (F.map g.asHom).toLinearMap
    map_one' := by
      change (F.map (𝟙 _)).toLinearMap = _
      rw [F.id]; rfl
    map_mul' := by
      intro g h
      rw [End.mul_asHom,F.comp]
      rfl
  }
  grade := F.grade ⟨b⟩
  mul := fun g => map_mul (F.map g.asHom)
  stable := fun g => F.stable g.asHom

abbrev Sequence (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  System k X ⥤ E₂CohomologicalSpectralSequence (ModuleCat.{w} k)

lemma zero_of_iso {S T : E₂CohomologicalSpectralSequence (ModuleCat.{w} k)}
    (e : S ≅ T) (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ)
    (h : (S.page r hr).d x y = 0) : (T.page r hr).d x y = 0 := by
  let h₁ := e.hom.hom r hr
  let h₂ := e.inv.hom r hr
  have inv : h₂.f x ≫ h₁.f x = 𝟙 _ := by
    change ((e.inv ≫ e.hom).hom r hr).f x = 𝟙 _
    rw [e.inv_hom_id]; rfl
  have he := h₁.comm x y
  rw [h,Limits.zero_comp] at he
  rw [← id_comp ((T.page r hr).d x y),← inv,assoc,he,Limits.comp_zero]

variable [PathConnectedSpace X] (E : Sequence.{u,v,w} k X)

abbrev restricted : Pages.Family.{u,_,w} k (Rep.{u} k (FundamentalGroup X b)) :=
  fun M => E.obj (system b M)

theorem all_systems (h : Pages.Collapse (restricted b E)) : Pages.Collapse E.obj := by
  intro L r hr x y
  exact zero_of_iso (E.mapIso (restore b L)) _ _ _ _ (h (stalk b L) r hr x y)

variable {C : Serre.Base.{u,v,w} k (FundamentalGroup X b)} (F : Fibre k A)

/-- Collapse on every local system on the base, assuming the ordinary
page identifications and pairings for the associated systems. -/
theorem collapse (I : Serre.Identification (F.action b) (restricted b E) C)
    (cups : Serre.Pairings I) (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) (field : FieldRange k (A ⟨b⟩)) :
    Pages.Collapse E.obj :=
  all_systems b E (Serre.collapse I cups H even field)

theorem theorem_one [CharZero k] (I : Serre.Identification (F.action b) (restricted b E) C)
    (cups : Serre.Pairings I) (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) : Pages.Collapse E.obj :=
  collapse b E F I cups H even (.inl inferInstance)

theorem theorem_five [Finite k] (q : ℕ) [CharP k q] [hq : Fact q.Prime]
    (dim : Module.finrank k (A ⟨b⟩) < q)
    (I : Serre.Identification (F.action b) (restricted b E) C)
    (cups : Serre.Pairings I) (H : WeightedCI (F.grade ⟨b⟩))
    (even : ∀ i, Odd i → F.grade ⟨b⟩ i = ⊥) : Pages.Collapse E.obj :=
  collapse b E F I cups H even (.inr ⟨q,hq.out,inferInstance,inferInstance,dim⟩)

end Monodromy.LocalSystems
