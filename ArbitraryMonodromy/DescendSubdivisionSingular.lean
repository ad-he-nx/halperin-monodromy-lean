module

public import ArbitraryMonodromy.DescendAffine
public import ArbitraryMonodromy.SingularOrdinary

@[expose] public section

/-! Singular subdivision, computed by evaluating on the affine
subsimplices of a given singular simplex. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] {n m l : ℕ}

abbrev d (x : Simplex X n → k) : Simplex X (n+1) → k :=
  ordinaryD (ModuleCat.of k k) X n x

def realize (x : Simplex X n → k) (σ : Simplex X m) : Co k (Delta m) n :=
  fun v => x (σ.comp (affine v))

omit [Field k] in
lemma realize_id (x : Simplex X n → k) (σ : Simplex X n) :
    realize x σ (vertices n) = x σ := by
  rw [realize,affine_id]
  rfl

lemma affine_face (v : Vert (Delta m) (n+1)) (i : ℕ) :
    affine (face v i) = (affine v).comp (onDelta (omitAt n i)) := by
  have he : face v i = affine v ∘ (vertices (n+1) ∘ omitAt n i) :=
    funext fun _ => (affine_single v _).symm
  rw [he,affine_comp,affine_vertices]

lemma realize_d (x : Simplex X n → k) (σ : Simplex X m) :
    realize (d x) σ = δ (realize x σ) := by
  funext v
  unfold realize d
  rw [δ_apply,ordinaryD_apply]
  apply sum_congr rfl
  intro i _
  rw [affine_face]
  rfl

lemma realize_comp (x : Simplex X n → k) (σ : Simplex X m) (v : Vert (Delta m) l) :
    realize x (σ.comp (affine v)) = pre (affine v) (realize x σ) := by
  funext w
  rw [pre_apply,realize,realize,affine_comp]
  rfl

def refineC (x : Simplex X n → k) (σ : Simplex X n) : k :=
  sub (bar n) n (realize x σ) (vertices n)

def homC (x : Simplex X (n+1) → k) (σ : Simplex X n) : k :=
  hom (bar n) n (realize x σ) (vertices n)

lemma realize_refine (x : Simplex X n → k) (σ : Simplex X m) :
    realize (refineC x) σ = sub (bar m) n (realize x σ) := by
  funext v
  rw [realize,refineC,realize_comp,← (affine_preserves v).pre_sub,pre_apply,
    show affine v ∘ vertices n = v from funext (affine_single v)]

lemma realize_hom (x : Simplex X (n+1) → k) (σ : Simplex X m) :
    realize (homC x) σ = hom (bar m) n (realize x σ) := by
  funext v
  rw [realize,homC,realize_comp,← (affine_preserves v).pre_hom,pre_apply,
    show affine v ∘ vertices n = v from funext (affine_single v)]

lemma refine_closed (x : Simplex X n → k) (hx : d x = 0) : d (refineC x) = 0 := by
  funext σ
  rw [← realize_id (d (refineC x)) σ,realize_d,realize_refine,← sub_δ,← realize_d,hx,show
    realize (0 : Simplex X (n+1) → k) σ = 0 from rfl,map_zero]
  rfl

lemma hom_closed (x : Simplex X (n+1) → k) (hx : d x = 0) :
    d (homC x) = x - refineC x := by
  funext σ
  have he := hom_δ (bar (n+1)) (realize x σ)
  rw [← realize_d,hx,show realize (0 : Simplex X (n+2) → k) σ = 0 from rfl,map_zero] at he
  rw [← realize_id (d (homC x)) σ,realize_d,realize_hom,← sub_eq_zero.mp he.symm,Pi.sub_apply,realize_id]
  rfl

end Monodromy.Singular.Subdivision
