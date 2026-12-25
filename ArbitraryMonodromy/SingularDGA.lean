module

public import ArbitraryMonodromy.FilteredDiagram

@[expose] public section

/-! Nonnegative unital graded-commutative differential algebras. We
specify the output degree of a product explicitly so that multiplication
in diagrams and in compatible boundary assignments is pointwise. -/

noncomputable section
namespace Monodromy.PL
variable {k : Type} [Field k]

structure DGA (k : Type) [Field k] where
  obj (n : ℕ) : ModuleCat.{0} k
  d (n : ℕ) : obj n →ₗ[k] obj (n+1)
  dd (n : ℕ) (x : obj n) : d (n+1) (d n x) = 0
  unit : obj 0
  closed : d 0 unit = 0
  mul (i j n : ℕ) (e : i+j=n) : obj i →ₗ[k] obj j →ₗ[k] obj n
  one_mul (i : ℕ) (x : obj i) : mul 0 i i (by omega) unit x = x
  mul_one (i : ℕ) (x : obj i) : mul i 0 i rfl x unit = x
  comm (i j : ℕ) (x : obj i) (y : obj j) :
    mul i j (i+j) rfl x y = (-1:k)^(i*j) • mul j i (i+j) (by omega) y x
  assoc (i j l : ℕ) (x : obj i) (y : obj j) (z : obj l) :
    mul (i+j) l (i+j+l) rfl (mul i j (i+j) rfl x y) z =
      mul i (j+l) (i+j+l) (by omega) x (mul j l (j+l) rfl y z)
  leibniz (i j : ℕ) (x : obj i) (y : obj j) :
    d (i+j) (mul i j (i+j) rfl x y) =
      mul (i+1) j (i+j+1) (by omega) (d i x) y +
        (-1:k)^i • mul i (j+1) (i+j+1) (by omega) x (d j y)

namespace DGA

structure Contract (A : DGA k) where
  aug : A.obj 0 →ₗ[k] k
  h (n : ℕ) : A.obj (n+1) →ₗ[k] A.obj n
  aug_unit : aug A.unit = 1
  zero (x : A.obj 0) : h 0 (A.d 0 x) + aug x • A.unit = x
  succ (n : ℕ) (x : A.obj (n+1)) :
    A.d n (h n x) + h (n+1) (A.d (n+1) x) = x

structure Hom (A B : DGA k) where
  map (i : ℕ) : A.obj i →ₗ[k] B.obj i
  map_d (i : ℕ) (x : A.obj i) : map (i+1) (A.d i x) = B.d i (map i x)
  map_unit : map 0 A.unit = B.unit
  map_mul (i j n : ℕ) (e : i+j=n) (x : A.obj i) (y : A.obj j) :
    map n (A.mul i j n e x y) = B.mul i j n e (map i x) (map j y)

structure Cone (B : DGA k) where
  A : DGA k
  contract : A.Contract
  res : A.Hom B
  onto (n : ℕ) : Function.Surjective (res.map n)

end DGA
end Monodromy.PL
