module

public import ArbitraryMonodromy.DescendOrbitCover

@[expose] public section

/-! Vanishing on a subspace and relative representatives. A positive-degree
primitive may be made relative whenever the restricted cohomology in its
degree vanishes. -/

noncomputable section
namespace Monodromy.Singular.Orbit
open Scalar
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {G : Type z} [Group G] [MulAction G X]
    [ContinuousConstSMul G X] {π : C(X,Y)} {A B : Set Y} {n : ℕ}

def Vanish (U : Set X) (x : co k X n) := ∀ σ : Simplex X n, Set.range σ ⊆ U → x σ = 0

lemma vanish_iff {U : Set X} {x : co k X n} : Vanish U x ↔ res (inc U) x = 0 := by
  constructor
  · intro h
    funext σ
    exact h _ (by rintro _ ⟨p,rfl⟩; exact (σ p).property)
  · intro h σ hs
    exact congrFun h (narrow σ hs)

lemma Vanish.diff {U : Set X} {x : co k X n} (h : Vanish U x) : Vanish U (d x) := by
  rw [vanish_iff,← d_res,vanish_iff.mp h,map_zero]

lemma Vanish.small {U V : Set X} {x : co k X (n+1)}
    (hu : Vanish U x) (hv : Vanish V x) (h : d x = 0)
    (uo : IsOpen U) (vo : IsOpen V) (cover : U ∪ V = Set.univ) :
    ∃ y : co k X n, d y = x ∧ Vanish U y ∧ Vanish V y := by
  obtain ⟨y,hy,hs⟩ := small_exact uo vo cover x h (fun σ hσ => hσ.elim (hu σ) (hv σ))
  exact ⟨y,hy,fun σ hσ => hs σ (.inl hσ),fun σ hσ => hs σ (.inr hσ)⟩

lemma relative {U : Set X} (x : co k X (n+1)) (h : Vanish U (d x))
    (acyc : Subsingleton (H k U (n+1))) :
    ∃ x' : co k X (n+1), d x' = d x ∧ Vanish U x' := by
  let c : Z k U (n+1) := ⟨res (inc U) x, (d_res _ _).trans (vanish_iff.mp h)⟩
  obtain ⟨u,hu⟩ := (Scalar.zero_iff c).mp (acyc.elim _ _)
  obtain ⟨y,rfl⟩ := res_surj (inc U) Subtype.val_injective u
  refine ⟨x-d y,?_,?_⟩
  · rw [map_sub,show d (d y) = 0 from (D k X).dd _ (L k X) y,sub_zero]
  · change d (res (inc U) y) = res (inc U) x at hu
    rw [vanish_iff,map_sub,← d_res,hu,sub_self]

lemma equal_diff {U : Set X} {x y : co k X n}
    (h : ∀ σ : Simplex X n, Set.range σ ⊆ U → x σ = y σ)
    (τ : Simplex X (n+1)) (ht : Set.range τ ⊆ U) : d x τ = d y τ := by
  have he : Vanish U (x-y) := fun σ hs => sub_eq_zero.mpr (h σ hs)
  have he' := he.diff τ ht
  rwa [map_sub,Pi.sub_apply,sub_eq_zero] at he'

lemma dd (x : co k X n) : d (d x) = 0 := (D k X).dd _ (L k X) x

end Monodromy.Singular.Orbit
