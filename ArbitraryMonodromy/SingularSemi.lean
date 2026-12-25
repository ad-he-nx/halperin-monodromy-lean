module

public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! Semisimplicial maps and induced maps on the cohomology of
unnormalized cochains. Only the faces are needed to construct a
homotopy inverse, so degenerate simplices need no special treatment. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w z b c d r s t

structure Semi where
  obj : ℕ → Type v
  face : ∀ {n}, obj (n+1) → ℕ → obj n
  twice : ∀ {n} (x : obj (n+2)) (i j : ℕ), i ≤ j →
    face (face x (j+1)) i = face (face x i) j
  large : ∀ {n} (x : obj (n+1)) (i : ℕ), n+1 ≤ i → face x i = face x (n+1)

namespace Semi

abbrev δ (n i : ℕ) := onDelta (omitAt n i)

lemma δ_twice (n i j : ℕ) (h : i ≤ j) :
    (δ (n+1) (j+1)).comp (δ n i) = (δ (n+1) i).comp (δ n j) := by
  rw [δ,δ,δ,δ,← onDelta_comp,← onDelta_comp,two_faces n i j h]

lemma omit_large (n i : ℕ) (h : n+1 ≤ i) : omitAt n i = omitAt n (n+1) := by
  ext j
  simp only [omit_val]
  split_ifs <;> omega

def singular (X : Type v) [TopologicalSpace X] : Semi.{v} where
  obj n := Simplex X n
  face x i := x.comp (δ _ i)
  twice x i j h := congrArg x.comp (δ_twice _ i j h)
  large x i h := congrArg (fun f => x.comp (onDelta f)) (omit_large _ i h)

structure Map (S : Semi.{v}) (T : Semi.{w}) where
  app : ∀ {n}, S.obj n → T.obj n
  face : ∀ {n} (x : S.obj (n+1)) i, T.face (app x) i = app (S.face x i)

variable {S : Semi.{v}} {T : Semi.{w}} {U : Semi.{z}}

def ident (S : Semi) : Map S S where
  app x := x
  face _ _ := rfl

def Map.comp (g : Map T U) (f : Map S T) : Map S U where
  app x := g.app (f.app x)
  face x i := by rw [g.face,f.face]

def ofContinuous {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (f : C(X,Y)) : Map (singular X) (singular Y) where
  app x := f.comp x
  face _ _ := rfl

structure Theory {k : Type u} [Field k] (V : ModuleCat.{u} k) (S : Semi.{v})
    {X : Type b} [TopologicalSpace X] (D : CochainData.{u,b,r} k X) where
  ev : ∀ n : ℕ, (D.C n).obj (constant X V) ≃ₗ[k] (S.obj n → V)
  d : ∀ {n} (x : (D.C n).obj (constant X V)) (a : S.obj (n+1)),
    ev (n+1) (D.d n (constant X V) x) a =
      ∑ i ∈ Finset.range (n+2), (-1:k)^i • ev n x (S.face a i)

variable {k : Type u} [Field k] {V : ModuleCat.{u} k}
    {X : Type b} [TopologicalSpace X] {Y : Type c} [TopologicalSpace Y]
    {Z : Type d} [TopologicalSpace Z]
    {DX : CochainData.{u,b,r} k X} {DY : CochainData.{u,c,s} k Y}
    {DZ : CochainData.{u,d,t} k Z}
    (A : Theory V S DX) (B : Theory V T DY) (C : Theory V U DZ)

def classicalTheory (X : Type v) [TopologicalSpace X] (V : ModuleCat.{u} k) :
    Theory V (singular X) (D k X) where
  ev _ := LinearEquiv.refl _ _
  d x a := ordinaryD_apply (V := V) x a

namespace Theory

def pre (f : Map S T) (n : ℕ) :
    (DY.C n).obj (constant Y V) →ₗ[k] (DX.C n).obj (constant X V) :=
  (A.ev n).symm.toLinearMap.comp ((LinearMap.funLeft k V f.app).comp (B.ev n).toLinearMap)

lemma ev_pre (f : Map S T) {n : ℕ} (x : (DY.C n).obj (constant Y V)) (a : S.obj n) :
    A.ev n (A.pre B f n x) a = B.ev n x (f.app a) := by
  unfold pre
  simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  rfl

lemma pre_d (f : Map S T) {n : ℕ} (x : (DY.C n).obj (constant Y V)) :
    A.pre B f (n+1) (DY.d n (constant Y V) x) = DX.d n (constant X V) (A.pre B f n x) := by
  apply (A.ev _).injective
  funext a
  simp only [A.d,ev_pre,B.d,f.face]

def cycles (f : Map S T) (n : ℕ) :
    DY.cycles n (constant Y V) →ₗ[k] DX.cycles n (constant X V) :=
  ((A.pre B f n).comp (DY.cycles n (constant Y V)).subtype).codRestrict _ (by
    intro x
    change DX.d n (constant X V) (A.pre B f n x.val) = 0
    rw [← pre_d,show DY.d n (constant Y V) x.val = 0 from x.property,map_zero])

lemma boundaries (f : Map S T) (n : ℕ) :
    DY.boundaries n (constant Y V) ≤
      (DX.boundaries n (constant X V)).comap (A.cycles B f n) := by
  cases n with
  | zero => rw [CochainData.boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨A.pre B f n z,Subtype.ext (A.pre_d B f z).symm⟩

def induce (f : Map S T) (n : ℕ) :
    DY.Group n (constant Y V) →ₗ[k] DX.Group n (constant X V) :=
  (DY.boundaries n (constant Y V)).mapQ _ (A.cycles B f n) (A.boundaries B f n)

lemma induce_toH (f : Map S T) {n : ℕ} (x : DY.cycles n (constant Y V)) :
    A.induce B f n (DY.toH n _ x) = DX.toH n _ (A.cycles B f n x) := rfl

lemma induce_ident (n : ℕ) : A.induce A (ident S) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := DX.onto n (constant X V) x
  rw [induce_toH,LinearMap.id_apply]
  apply congrArg (DX.toH _ _)
  apply Subtype.ext
  apply (A.ev n).injective
  exact funext fun a => A.ev_pre A (ident S) z.val a

lemma induce_comp (f : Map S T) (g : Map T U) (n : ℕ) :
    A.induce C (g.comp f) n = (A.induce B f n).comp (B.induce C g n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := DZ.onto n (constant Z V) x
  rw [induce_toH,LinearMap.comp_apply,induce_toH,induce_toH]
  apply congrArg (DX.toH _ _)
  apply Subtype.ext
  apply (A.ev n).injective
  funext a
  exact (A.ev_pre C (g.comp f) z.val a).trans
    ((A.ev_pre B f (B.pre C g n z.val) a).trans (B.ev_pre C g z.val (f.app a))).symm

end Theory
end Semi
end Monodromy.Singular
