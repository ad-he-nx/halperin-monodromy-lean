module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! A semisimplicial diagram of nonnegatively graded cochain spaces
with a distinguished unit. The extension and contraction hypotheses
are kept separate from the operations. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]

abbrev Face (q p : ℕ) := Fin (q+1) ↪o Fin (p+1)

structure Diagram (k : Type) [Field k] where
  obj (p n : ℕ) : ModuleCat.{0} k
  d (p n : ℕ) : obj p n →ₗ[k] obj p (n+1)
  dd (p n : ℕ) (x : obj p n) : d p (n+1) (d p n x) = 0
  unit (p : ℕ) : obj p 0
  closed (p : ℕ) : d p 0 (unit p) = 0
  res {p q : ℕ} (f : Face q p) (n : ℕ) : obj p n →ₗ[k] obj q n
  res_id (p n : ℕ) (x : obj p n) : res (RelEmbedding.refl (· ≤ ·)) n x = x
  res_comp {p q t : ℕ} (f : Face q p) (g : Face t q) (n : ℕ) (x : obj p n) :
    res g n (res f n x) = res (g.trans f) n x
  res_d {p q : ℕ} (f : Face q p) (n : ℕ) (x : obj p n) :
    res f (n+1) (d p n x) = d q n (res f n x)
  res_unit {p q : ℕ} (f : Face q p) : res f 0 (unit p) = unit q

namespace Diagram
variable {A B : Diagram k} {p q r n i j : ℕ}

structure Contract (A : Diagram k) (p : ℕ) where
  aug : A.obj p 0 →ₗ[k] k
  h (n : ℕ) : A.obj p (n+1) →ₗ[k] A.obj p n
  aug_unit : aug (A.unit p) = 1
  zero (x : A.obj p 0) : h 0 (A.d p 0 x) + aug x • A.unit p = x
  succ (n : ℕ) (x : A.obj p (n+1)) :
    A.d p n (h n x) + h (n+1) (A.d p (n+1) x) = x

def Extend (A : Diagram k) : Prop :=
  ∀ (p n : ℕ) (b : ∀ q, q < p → Face q p → A.obj q n),
    (∀ q hq f r (hr : r < q) (g : Face r q),
      A.res g n (b q hq f) = b r (lt_trans hr hq) (g.trans f)) →
    ∃ x, ∀ q hq f, A.res f n x = b q hq f

structure Product (A : Diagram k) where
  mul (p i j n : ℕ) (e : i+j=n) : A.obj p i →ₗ[k] A.obj p j →ₗ[k] A.obj p n
  unit (p : ℕ) : mul p 0 0 0 rfl (A.unit p) (A.unit p) = A.unit p
  natural {p q : ℕ} (f : Face q p) (i j n : ℕ) (e : i+j=n) (x : A.obj p i) (y : A.obj p j) :
    A.res f n (mul p i j n e x y) = mul q i j n e (A.res f i x) (A.res f j y)
  leibniz (p i j : ℕ) (x : A.obj p i) (y : A.obj p j) :
    A.d p (i+j) (mul p i j (i+j) rfl x y) =
      mul p (i+1) j (i+j+1) (by omega) (A.d p i x) y +
        (-1:k)^i • mul p i (j+1) (i+j+1) (by omega) x (A.d p j y)

end Diagram
end Monodromy.PL
