module

public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! The canonical map from scalar cohomology tensored with a vector
space to singular cohomology with constant coefficients. -/

noncomputable section
namespace Monodromy.Singular.UCT
open LocalSystems CategoryTheory TensorProduct
universe u v w
variable {k : Type u} [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ)
    {V W U : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U]


def coeff (f : V →ₗ[k] W) :
    constant X (ModuleCat.of k V) ⟶ constant X (ModuleCat.of k W) :=
  (CategoryTheory.Functor.const _).map (ModuleCat.ofHom f)

def hom (f : V →ₗ[k] W) :
    Ordinary (ModuleCat.of k V) X n →ₗ[k] Ordinary (ModuleCat.of k W) X n :=
  (D k X).change n (coeff X f)

lemma hom_id (V : Type u) [AddCommGroup V] [Module k V] :
    hom X n (LinearMap.id : V →ₗ[k] V) = LinearMap.id :=
  (D k X).change_id n (constant X (ModuleCat.of k V))

lemma hom_comp (g : W →ₗ[k] U) (f : V →ₗ[k] W) :
    hom X n (g.comp f) = (hom X n g).comp (hom X n f) :=
  (D k X).change_comp n (coeff X f) (coeff X g)

lemma hom_add (f g : V →ₗ[k] W) :
    hom X n (f+g) = hom X n f + hom X n g :=
  (D k X).change_add n (coeff X f) (coeff X g)

lemma hom_smul (c : k) (f : V →ₗ[k] W) :
    hom X n (c • f) = c • hom X n f := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (D k X).onto n (constant X (ModuleCat.of k V)) z
  rw [hom,hom,LinearMap.smul_apply,CochainData.change_toH,CochainData.change_toH,← map_smul]
  apply congrArg ((D k X).toH _ _)
  exact Subtype.ext rfl

def times (v : V) : k →ₗ[k] V := (LinearMap.id : k →ₗ[k] k).smulRight v

lemma times_apply (v : V) (x : k) : times v x = x • v := rfl

def extend (V : Type u) [AddCommGroup V] [Module k V] :
    V ⊗[k] H k X n →ₗ[k] Ordinary (ModuleCat.of k V) X n :=
  TensorProduct.lift {
    toFun := fun v => hom X n (times v)
    map_add' := fun x y => by
      rw [← hom_add]
      exact congrArg (hom X n) (LinearMap.ext fun c => smul_add c x y)
    map_smul' := fun c x => by
      rw [RingHom.id_apply,← hom_smul]
      exact congrArg (hom X n) (LinearMap.ext fun d => smul_comm d c x) }

lemma extend_tmul (v : V) (x : H k X n) :
    extend X n V (v ⊗ₜ[k] x) = hom X n (times v) x := rfl

lemma natural_tmul (f : V →ₗ[k] W) (v : V) (x : H k X n) :
    hom X n f (extend X n V (v ⊗ₜ[k] x)) = extend X n W (f v ⊗ₜ[k] x) := by
  have e : f.comp (times v) = times (f v) := LinearMap.ext fun c => map_smul f c v
  rw [extend_tmul,extend_tmul,← LinearMap.comp_apply,← hom_comp,e]

lemma natural (f : V →ₗ[k] W) (x : V ⊗[k] H k X n) :
    hom X n f (extend X n V x) =
      extend X n W (TensorProduct.map f LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul v x => rw [map_tmul,LinearMap.id_apply,natural_tmul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

lemma coordinate (f : V →ₗ[k] k) (v : V) (x : H k X n) :
    hom X n f (extend X n V (v ⊗ₜ[k] x)) = f v • x := by
  have e : times (f v) = (f v) • (LinearMap.id : k →ₗ[k] k) :=
    LinearMap.ext fun c => mul_comm c (f v)
  rw [natural_tmul,extend_tmul,e,hom_smul,hom_id,LinearMap.smul_apply,LinearMap.id_apply]

end Monodromy.Singular.UCT
