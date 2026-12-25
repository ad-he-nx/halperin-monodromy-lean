module

public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! The cochain row of Mayer–Vietoris. Ordinary cochains restrict
surjectively onto the pairs that agree on the intersection. The kernel
consists precisely of cochains vanishing on small simplices. -/

noncomputable section
namespace Monodromy.Singular.MV
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {n : ℕ}

abbrev co (k : Type u) (X : Type v) [TopologicalSpace X] (n : ℕ) := Simplex X n → k

abbrev d : co k X n →ₗ[k] co k X (n+1) := ordinaryD (ModuleCat.of k k) X n

lemma dd (x : co k X n) : d (d x) = 0 := (D k X).dd _ (constant X (ModuleCat.of k k)) x

def res (f : ContinuousMap Y X) : co k X n →ₗ[k] co k Y n where
  toFun x σ := x (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma res_d (f : ContinuousMap Y X) (x : co k X n) : res f (d x) = d (res f x) :=
  pre_d f (L := constant X (ModuleCat.of k k)) x

lemma comp_inj (f : ContinuousMap Y X) (hf : Function.Injective f) :
    Function.Injective (fun σ : Simplex Y n => f.comp σ) := by
  intro σ τ e
  exact ContinuousMap.ext fun p => hf (congrArg (fun z => z p) e)

lemma res_surj (f : ContinuousMap Y X) (hf : Function.Injective f) :
    Function.Surjective (res f (k := k) (n := n)) := by
  intro y
  exact ⟨Function.extend _ y 0,funext ((comp_inj f hf).extend_apply y 0)⟩

abbrev both (k : Type u) (U V : Set X) (n : ℕ) := co k U n × co k V n

def dPair : both k U V n →ₗ[k] both k U V (n+1) := d.prodMap d

lemma square (y : both k U V n) : dPair (dPair y) = 0 := Prod.ext (dd y.1) (dd y.2)

def inc (U : Set X) : ContinuousMap U X := ⟨Subtype.val,continuous_subtypeVal⟩

def left (U V : Set X) : ContinuousMap (U ∩ V : Set X) U :=
  ContinuousMap.inclusion Set.inter_subset_left

def right (U V : Set X) : ContinuousMap (U ∩ V : Set X) V :=
  ContinuousMap.inclusion Set.inter_subset_right

def ρ (U V : Set X) : co k X n →ₗ[k] both k U V n := (res (inc U)).prod (res (inc V))

def Δ : both k U V n →ₗ[k] co k (U ∩ V : Set X) n :=
  (res (left U V)).comp (LinearMap.fst k _ _) -
    (res (right U V)).comp (LinearMap.snd k _ _)

lemma Δ_apply (y : both k U V n) : Δ y = res (left U V) y.1 - res (right U V) y.2 := rfl

lemma ρ_d (U V : Set X) (x : co k X n) : ρ U V (d x) = dPair (ρ U V x) :=
  Prod.ext (res_d _ _) (res_d _ _)

lemma Δ_d (y : both k U V n) : Δ (dPair y) = d (Δ y) := by
  change res (left U V) (d y.1) - res (right U V) (d y.2) = _
  rw [res_d,res_d,Δ_apply,map_sub]

lemma Δ_ρ (U V : Set X) (x : co k X n) : Δ (ρ U V x) = 0 := sub_self _

lemma Δ_surj (z : co k (U ∩ V : Set X) n) : ∃ y : both k U V n, Δ y = z := by
  have hi : Function.Injective (left U V) := Set.inclusion_injective Set.inter_subset_left
  obtain ⟨u,hu⟩ := res_surj (left U V) hi z
  exact ⟨(u,0),by rw [Δ_apply]; dsimp; rw [map_zero,sub_zero,hu]⟩

lemma common {σ : Simplex U n} {τ : Simplex V n} (e : (inc U).comp σ = (inc V).comp τ) :
    ∃ a : Simplex (U ∩ V : Set X) n, (left U V).comp a = σ ∧ (right U V).comp a = τ := by
  let a : Simplex (U ∩ V : Set X) n :=
    ⟨fun p => ⟨(σ p).val,(σ p).property,by
      have ep : (σ p).val = (τ p).val := congrArg (fun z => z p) e
      rw [ep]; exact (τ p).property⟩,continuous_subtypeVal.comp σ.continuous |>.subtype_mk _⟩
  exact ⟨a,rfl,ContinuousMap.ext fun p => Subtype.ext (congrArg (fun z => z p) e)⟩

lemma glue (y : both k U V n) (hy : Δ y = 0) : ∃ x, ρ U V x = y := by
  let f := fun σ : Simplex U n => (inc U).comp σ
  let g := fun τ : Simplex V n => (inc V).comp τ
  let b := Function.extend g y.2 0
  let x := Function.extend f y.1 b
  have hu (σ) : x (f σ) = y.1 σ := (comp_inj _ Subtype.val_injective).extend_apply y.1 b σ
  refine ⟨x,Prod.ext (funext hu) (funext fun τ => ?_)⟩
  change x (g τ) = y.2 τ
  by_cases e : ∃ σ, f σ = g τ
  · obtain ⟨σ,e⟩ := e
    rw [← e,hu]
    obtain ⟨a,hs,ht⟩ := common e
    rw [Δ_apply,sub_eq_zero] at hy
    have H := congrFun hy a
    change y.1 ((left U V).comp a) = y.2 ((right U V).comp a) at H
    rwa [hs,ht] at H
  · exact (Function.extend_apply' y.1 b _ e).trans
      ((comp_inj _ Subtype.val_injective).extend_apply y.2 0 τ)

lemma small_iff (U V : Set X) (x : co k X n) :
    ρ U V x = 0 ↔ ∀ σ : Simplex X n, Set.range σ ⊆ U ∨ Set.range σ ⊆ V → x σ = 0 := by
  constructor
  · intro hx σ h
    rcases h with hu|hv
    · let τ : Simplex U n := ⟨fun p => ⟨σ p,hu ⟨p,rfl⟩⟩,σ.continuous.subtype_mk _⟩
      exact congrFun (congrArg Prod.fst hx) τ
    · let τ : Simplex V n := ⟨fun p => ⟨σ p,hv ⟨p,rfl⟩⟩,σ.continuous.subtype_mk _⟩
      exact congrFun (congrArg Prod.snd hx) τ
  · intro h
    apply Prod.ext
    · funext σ
      exact h ((inc U).comp σ) (.inl (by rintro _ ⟨p,rfl⟩; exact (σ p).property))
    · funext σ
      exact h ((inc V).comp σ) (.inr (by rintro _ ⟨p,rfl⟩; exact (σ p).property))

/-- The acyclicity of cochains vanishing on the two open sets. -/
def Acyclic (k : Type u) [Field k] (U V : Set X) : Prop :=
  ∀ {n : ℕ} (x : co k X (n+1)), d x = 0 → ρ U V x = 0 →
    ∃ y, d y = x ∧ ρ U V y = 0

def Excision (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] : Prop :=
  ∀ {U V : Set X}, IsOpen U → IsOpen V → U ∪ V = Set.univ → Acyclic k U V

lemma glue_closed (h : Acyclic k U V) (y : both k U V n) (hy : Δ y = 0)
    (hc : dPair y = 0) : ∃ x, d x = 0 ∧ ρ U V x = y := by
  obtain ⟨x,rfl⟩ := glue y hy
  obtain ⟨z,hz,hr⟩ := h (d x) (dd x) ((ρ_d _ _ _).trans hc)
  exact ⟨x-z,by rw [map_sub,hz,sub_self],by rw [map_sub,hr,sub_zero]⟩

end Monodromy.Singular.MV
