module

public import ArbitraryMonodromy.SingularSimplex

@[expose] public section

/-!
Unnormalized singular cochains with local coefficients. Each simplex
contributes a vector in its stalk at the first vertex. Pullback along a
simplex operator transports from the new first vertex to the original one.
-/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory Convexity
universe u v
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {l m n : ℕ} {L M N : System k X}

abbrev Cochains (L : System k X) (n : ℕ) :=
  (σ : Simplex X n) → L.obj ⟨σ (first n)⟩

def change (f : L ⟶ M) (n : ℕ) : Cochains L n →ₗ[k] Cochains M n where
  toFun x σ := (f.app _).hom (x σ)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

abbrev C (n : ℕ) : System k X ⥤ ModuleCat.{max u v} k where
  obj L := ModuleCat.of k (Cochains L n)
  map f := ModuleCat.ofHom (change f n)
  map_id L := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

instance additive (n : ℕ) : (C (X := X) (k := k) n).Additive where
  map_add := by
    intro L M f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def evaluate (σ : Simplex X n) (p : Delta n) : (C n).obj L →ₗ[k] L.obj ⟨σ p⟩ where
  toFun x := (L.map (edge σ (first n) p)).hom (x σ)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

lemma evaluate_first (σ : Simplex X n) (x : (C n).obj L) :
    evaluate σ (first n) x = x σ := by
  change (L.map (edge σ (first n) (first n))).hom (x σ) = _
  rw [edge_refl,L.map_id,ModuleCat.hom_id]
  rfl

lemma evaluate_transport (σ : Simplex X n) (p q : Delta n) (x : (C n).obj L) :
    (L.map (edge σ p q)).hom (evaluate σ p x) = evaluate σ q x := by
  change (L.map _).hom ((L.map (edge σ (first n) p)).hom (x σ)) = _
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,edge_trans]
  rfl

def restrict (L : System k X) (f : ContinuousMap (Delta m) (Delta n)) :
    (C m).obj L →ₗ[k] (C n).obj L where
  toFun x σ := (L.map (edge σ (f (first m)) (first n))).hom (x (σ.comp f))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma evaluate_restrict (f : ContinuousMap (Delta m) (Delta n))
    (σ : Simplex X n) (p : Delta m) (x : (C m).obj L) :
    evaluate σ (f p) (restrict L f x) = evaluate (σ.comp f) p x := by
  change (L.map (edge σ (first n) (f p))).hom
    ((L.map (edge σ (f (first m)) (first n))).hom (x (σ.comp f))) =
      (L.map (edge (σ.comp f) (first m) p)).hom (x (σ.comp f))
  rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,edge_trans,edge_comp]

def pull (L : System k X) (f : Fin (m+1) →o Fin (n+1)) :
    (C m).obj L →ₗ[k] (C n).obj L := restrict L (onDelta f)

lemma pull_id (L : System k X) (n : ℕ) (x : (C n).obj L) :
    pull L (OrderHom.id (α := Fin (n+1))) x = x := by
  rw [pull,onDelta_id]
  apply funext
  intro σ
  change (L.map (edge σ (first n) (first n))).hom _ = _
  rw [edge_refl,L.map_id,ModuleCat.hom_id]
  rfl

lemma pull_comp (L : System k X) (f : Fin (l+1) →o Fin (m+1))
    (g : Fin (m+1) →o Fin (n+1)) (x : (C l).obj L) :
    pull L g (pull L f x) = pull L (g.comp f) x := by
  unfold pull
  rw [onDelta_comp]
  apply funext
  intro σ
  change (L.map (edge σ (onDelta g (first m)) (first n))).hom
    ((L.map (edge (σ.comp (onDelta g)) (onDelta f (first l)) (first m))).hom
     (x ((σ.comp (onDelta g)).comp (onDelta f)))) = _
  rw [edge_comp,← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,edge_trans]
  rfl

lemma pull_natural (u : L ⟶ M) (f : Fin (m+1) →o Fin (n+1)) (x : (C m).obj L) :
    pull M f (((C m).map u).hom x) = ((C n).map u).hom (pull L f x) := by
  apply funext
  intro σ
  have H := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (u.naturality (edge σ (onDelta f (first m)) (first n)))) (x (σ.comp (onDelta f)))
  exact H.symm

end Monodromy.Singular
