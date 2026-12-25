module

public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! Restriction and extension of scalar cochains and cocycles. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {T : Type z} [TopologicalSpace T] {n : ℕ}

namespace Scalar

abbrev co (k : Type u) (X : Type v) [TopologicalSpace X] (n : ℕ) := Simplex X n → k

abbrev L (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  constant X (ModuleCat.of k k)

abbrev d : co k X n →ₗ[k] co k X (n+1) :=
  ordinaryD (ModuleCat.of k k) X n

abbrev Z (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] (n : ℕ) :=
  (D k X).cycles n (L k X)

abbrev cls : Z k X n →ₗ[k] H k X n := (D k X).toH n _

def res (f : C(X,Y)) : co k Y n →ₗ[k] co k X n where
  toFun x σ := x (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma res_apply (f : C(X,Y)) (x : co k Y n) (σ : Simplex X n) :
    res f x σ = x (f.comp σ) := rfl

lemma d_res (f : C(X,Y)) (x : co k Y n) : d (res f x) = res f (d x) :=
  (pre_d f (L := L k Y) (n := n) x).symm

lemma res_comp (g : C(Y,T)) (f : C(X,Y)) (x : co k T n) :
    res f (res g x) = res (g.comp f) x := rfl

lemma res_surj (f : C(X,Y)) (hf : Function.Injective f) :
    Function.Surjective (res (k := k) (n := n) f) := by
  intro x
  let i := fun σ : Simplex X n => f.comp σ
  have hi : Function.Injective i := fun {_ _} a => ContinuousMap.ext fun p =>
    hf (DFunLike.congr_fun a p)
  exact ⟨Function.extend i x 0,funext fun σ => hi.extend_apply _ _ _⟩

abbrev pull (f : C(X,Y)) : Z k Y n →ₗ[k] Z k X n := preCycles f (L k Y) n

lemma pull_val (f : C(X,Y)) (x : Z k Y n) :
    (pull f x).val = res f x.val := rfl

lemma pull_cls (f : C(X,Y)) (x : Z k Y n) :
    mapH k f n (cls x) = cls (pull f x) := rfl

lemma zero_iff (x : Z k X (n+1)) : cls x = 0 ↔ ∃ z, d z = x.val :=
  (D k X).zero_iff x

lemma lift_cycle (f : C(X,Y)) (hf : Function.Injective f)
    (surj : Function.Surjective (mapH k f n)) :
    Function.Surjective (pull (k := k) (n := n) f) := by
  intro z
  obtain ⟨a,ha⟩ := surj (cls z)
  obtain ⟨b,rfl⟩ := (D k Y).onto n (L k Y) a
  change cls (pull f b) = cls z at ha
  cases n with
  | zero => exact ⟨b,(D k X).zero_injective _ ha⟩
  | succ n =>
    obtain ⟨y,hy⟩ := (zero_iff (z - pull f b)).mp (by rw [map_sub,ha,sub_self])
    obtain ⟨w,rfl⟩ := res_surj f hf y
    refine ⟨(D k Y).incoming n (L k Y) w + b,Subtype.ext ?_⟩
    change res f (d w + (show co k Y (n+1) from b.val)) = z.val
    rw [map_add,← d_res,hy]
    exact sub_add_cancel (show co k X (n+1) from z.val) (res f (show co k Y (n+1) from b.val))

end Scalar

end Monodromy.Singular
