module

public import ArbitraryMonodromy.FilteredAssemble
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Bilinear cochain maps out of the tensor product of diagrams,
with the Leibniz sign on the second summand of the differential.
The lower-degree formulas use exact degree witnesses to avoid
transporting cochains along arithmetic identities. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
variable {A C B : Diagram k} {p q r n i j : ℕ}
namespace Tensor

open scoped TensorProduct

lemma bilinear_extension (h : Extend B) {U V : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (p n : ℕ)
    (b : ∀ q, q < p → Face q p → U →ₗ[k] V →ₗ[k] B.obj q n)
    (match' : ∀ q hq f r (hr : r < q) (g : Face r q) x y,
      B.res g n (b q hq f x y) = b r (lt_trans hr hq) (g.trans f) x y) :
    ∃ T : U →ₗ[k] V →ₗ[k] B.obj p n, ∀ q hq f x y, B.res f n (T x y) = b q hq f x y := by
  obtain ⟨T,ht⟩ := linear_extension h p n
    (fun q hq f => TensorProduct.lift (b q hq f))
    (by
      intro q hq f r hr g
      refine DFunLike.congr_fun (f := (B.res g n).comp (TensorProduct.lift (b q hq f)))
        (g := TensorProduct.lift (b r (lt_trans hr hq) (g.trans f))) ?_
      apply TensorProduct.ext'
      intro x y
      rw [LinearMap.comp_apply,TensorProduct.lift.tmul,TensorProduct.lift.tmul,match' q hq f r hr])
  exact ⟨TensorProduct.curry T,fun q hq f x y => ht q hq f (x ⊗ₜ[k] y)⟩

abbrev At (A C B : Diagram k) (p : ℕ) :=
  ∀ (i j n : ℕ), i+j=n → A.obj p i →ₗ[k] C.obj p j →ₗ[k] B.obj p n

def Chain (T : At A C B p) : Prop :=
  ∀ (i j n : ℕ) (e : i+j=n) x y,
    B.d p n (T i j n e x y) = T (i+1) j (n+1) (by omega) (A.d p i x) y +
     (-1:k)^i • T i (j+1) (n+1) (by omega) x (C.d p j y)

structure Map (A C B : Diagram k) where
  app (p : ℕ) : At A C B p
  unit (p : ℕ) : app p 0 0 0 rfl (A.unit p) (C.unit p) = B.unit p
  chain (p : ℕ) : Chain (app p)
  natural {p q : ℕ} (f : Face q p) (i j n : ℕ) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    B.res f n (app p i j n e x y) = app q i j n e (A.res f i x) (C.res f j y)

abbrev HAt (A C B : Diagram k) (p : ℕ) :=
  ∀ (i j n : ℕ), i+j=n+1 → A.obj p i →ₗ[k] C.obj p j →ₗ[k] B.obj p n

def Compatible (p q : ℕ) (H : HAt A C B p) (K : HAt A C B q) : Prop :=
  ∀ (f : Face q p) i j n (e : i+j=n+1) x y,
    B.res f n (H i j n e x y) = K i j n e (A.res f i x) (C.res f j y)

def post (H : HAt A C B p) : At A C B p
  | _,_,0,_ => 0
  | i,j,n+1,e => (H i j n e).compr₂ (B.d p n)

def boundary (H : HAt A C B p) : At A C B p :=
  fun i j n e => post H i j n e +
    (H (i+1) j n (by omega)).comp (A.d p i) +
    (-1:k)^i • (H i (j+1) n (by omega)).compl₂ (C.d p j)

lemma post_zero (H : HAt A C B p) (e : i+j=0) (x : A.obj p i) (y : C.obj p j) :
    post H i j 0 e x y = 0 := rfl

lemma post_succ (H : HAt A C B p) (e : i+j=n+1) (x : A.obj p i) (y : C.obj p j) :
    post H i j (n+1) e x y = B.d p n (H i j n e x y) := rfl

lemma post_closed (H : HAt A C B p) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    B.d p n (post H i j n e x y) = 0 := by
  cases n with
  | zero => rw [post_zero,map_zero]
  | succ n => rw [post_succ,B.dd]

lemma boundary_apply (H : HAt A C B p) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    boundary H i j n e x y = post H i j n e x y +
      H (i+1) j n (by omega) (A.d p i x) y +
      (-1:k)^i • H i (j+1) n (by omega) x (C.d p j y) := rfl

lemma boundary_chain (H : HAt A C B p) : Chain (boundary H) := by
  intro i j n e x y
  rw [boundary_apply,boundary_apply,boundary_apply,post_succ,post_succ,
    map_add,map_add,post_closed,map_smul,A.dd,C.dd,LinearMap.map_zero₂,map_zero,
    smul_zero,add_zero,add_zero,zero_add,pow_succ,mul_neg_one,neg_smul,smul_add]
  abel

lemma boundary_unit (H : HAt A C B p) :
    boundary H 0 0 0 rfl (A.unit p) (C.unit p) = 0 := by
  rw [boundary_apply,post_zero,A.closed,C.closed,LinearMap.map_zero₂,map_zero,smul_zero,
    zero_add,zero_add]

def plus (H K : HAt A C B p) : HAt A C B p := fun i j n e => H i j n e + K i j n e

lemma boundary_add (H K : HAt A C B p) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    boundary (plus H K) i j n e x y = boundary H i j n e x y + boundary K i j n e x y := by
  rw [boundary_apply,boundary_apply,boundary_apply]
  have hp : post (plus H K) i j n e x y = post H i j n e x y + post K i j n e x y := by
    cases n with
    | zero => rw [post_zero,post_zero,post_zero,zero_add]
    | succ n =>
      rw [post_succ,post_succ,post_succ,← map_add]
      rfl
  rw [hp]
  simp only [plus,LinearMap.add_apply,smul_add]
  abel

lemma boundary_natural {H : HAt A C B p} {K : HAt A C B q} (hc : Compatible p q H K)
    (f : Face q p) (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    B.res f n (boundary H i j n e x y) =
      boundary K i j n e (A.res f i x) (C.res f j y) := by
  rw [boundary_apply,boundary_apply,map_add,map_add,map_smul,hc f,hc f,A.res_d,C.res_d]
  congr 2
  cases n with
  | zero => rw [post_zero,post_zero,map_zero]
  | succ n => rw [post_succ,post_succ,B.res_d,hc f]

end Tensor
end Diagram
end Monodromy.PL
