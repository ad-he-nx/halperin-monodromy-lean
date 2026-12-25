module

public import ArbitraryMonodromy.SerreReduction

@[expose] public section

/-! The representation M ⊗ Aⁱ, with the given monodromy restricted to
the i-th piece. Split each row into M ⊗ A before applying cohomology. -/

noncomputable section
namespace Monodromy.Serre
open CategoryTheory Module TensorProduct Pages Coefficients
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    {M N R : Rep.{u} k G}

def fibreRep (P : GradedAction k G A) (i : ℤ) : Representation k G (P.grade i) :=
  P.rep.subrepresentation _ (fun g x hx => P.stable g i x hx)

abbrev row (P : GradedAction k G A) (M : Rep.{u} k G) (i : ℤ) :=
  Rep.of (M.ρ.tprod (fibreRep P i))

def includeRow (P : GradedAction k G A) (M : Rep.{u} k G) (i : ℤ) :
    row P M i ⟶ total P M :=
  arrow (TensorProduct.map (LinearMap.id : M →ₗ[k] M) (P.grade i).subtype) (by
    intro g x
    change M ⊗[k] (P.grade i) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a => rfl)

def projectRow (p : Projectors P) (M : Rep.{u} k G) (i : ℤ) :
    total P M ⟶ row P M i :=
  arrow (TensorProduct.map (LinearMap.id : M →ₗ[k] M) ((p.proj i).codRestrict _ (p.mem i))) (by
    intro g x
    change M ⊗[k] A at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a =>
      change M.ρ g m ⊗ₜ[k] (⟨p.proj i (P.rep g a),_⟩ : P.grade i) =
        M.ρ g m ⊗ₜ[k] (⟨P.rep g (p.proj i a),_⟩ : P.grade i)
      exact congrArg (fun z : P.grade i => M.ρ g m ⊗ₜ[k] z) (Subtype.ext (p.equiv i g a)))

def rowChange (P : GradedAction k G A) (f : M ⟶ N) (i : ℤ) : row P M i ⟶ row P N i :=
  arrow (TensorProduct.map f.hom.toLinearMap (LinearMap.id : P.grade i →ₗ[k] P.grade i)) (by
    intro g x
    change M ⊗[k] (P.grade i) at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul m a =>
      change f.hom (M.ρ g m) ⊗ₜ[k] fibreRep P i g a =
        N.ρ g (f.hom m) ⊗ₜ[k] fibreRep P i g a
      rw [Rep.hom_comm_apply])

lemma include_project (p : Projectors P) (M : Rep.{u} k G) (i : ℤ) :
    includeRow P M i ≫ projectRow p M i = 𝟙 _ := by
  apply arrow_ext
  intro x
  change M ⊗[k] (P.grade i) at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul m a =>
    change m ⊗ₜ[k] ((p.proj i).codRestrict _ (p.mem i) a.val) = m ⊗ₜ[k] a
    apply congrArg (fun z : P.grade i => m ⊗ₜ[k] z)
    exact Subtype.ext ((p.on_grade i i _ a.property).trans (ite_eq_left rfl))

lemma project_include (p : Projectors P) (M : Rep.{u} k G) (i : ℤ) :
    projectRow p M i ≫ includeRow P M i = out p M i := by
  apply arrow_ext
  intro x
  change M ⊗[k] A at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul m a => rfl

lemma include_change (P : GradedAction k G A) (f : M ⟶ N) (i : ℤ) :
    rowChange P f i ≫ includeRow P N i = includeRow P M i ≫ change P f := by
  apply arrow_ext
  intro x
  change M ⊗[k] (P.grade i) at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul m a => rfl

end Monodromy.Serre
