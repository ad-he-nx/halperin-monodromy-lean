module

public import ArbitraryMonodromy.DescendGysinOrientation
public import ArbitraryMonodromy.DescendGysinExact
public import ArbitraryMonodromy.SingularHopfTransport
public import ArbitraryMonodromy.FilteredSphere
public import ArbitraryMonodromy.CupLength

@[expose] public section

/-! The complex projective cohomology presentation from the actual
Hopf fibration. Multiplicativity identifies d₂ with multiplication by
the transgression. The finite affine cover rules out an infinite
sequence of nonzero powers. -/

noncomputable section
namespace Monodromy.Projective.PU.Hopf
open Singular Singular.Fib
universe u

variable (k : Type u) [Field k]

def circleModel : Model k T (Fib.Sphere.Ring k) := by
  let := connected_T
  exact Fib.Sphere.sphereModel (d := 0) (Singular.Sphere.top k 0 dim_T)
    (Singular.Sphere.positive k 0 dim_T)

lemma circleGrade : (circleModel k).grade =
    piece (Truncated.weight Fib.Sphere.Idx.{u} 1) (Truncated.ideal Fib.Sphere.Idx.{u} k 2) := by
  let := connected_T
  exact Fib.Sphere.sphereModel_grade (d := 0) (Singular.Sphere.top k 0 dim_T)
    (Singular.Sphere.positive k 0 dim_T)

variable (ι : Type) [Fintype ι] (b : Lines ι)
def fibreModel : Model k (fibre (proj ι) b) (Fib.Sphere.Ring k) :=
  (circleModel k).pull
    (homotopyEquiv (ModuleCat.of k k) (circle ι b).toHomotopyEquiv)
    (mapH_cup (circle ι b).toContinuousMap)

lemma fibreGrade : (fibreModel k ι b).grade =
    piece (Truncated.weight Fib.Sphere.Idx.{u} 1) (Truncated.ideal Fib.Sphere.Idx.{u} k 2) :=
  ((circleModel k).pull_grade
    (homotopyEquiv (ModuleCat.of k k) (circle ι b).toHomotopyEquiv)
    (mapH_cup (circle ι b).toContinuousMap)).trans (circleGrade k)

def gysin [Nonempty ι] : Gysin k (Fib.Sphere.Ring k) (proj ι) := by
  let := connected_base ι
  exact (disk ι).orientedSequence b (fibreModel k ι b) (fibreGrade k ι b)
    (fun n => trivial ι k n ⟨b⟩)

def basepoint (n : ℕ) : Lines (Unit ⊕ Fin n) :=
  (center (Sum.inl ())).val

def euler (n : ℕ) : H k (Lines (Unit ⊕ Fin n)) 2 :=
  (gysin k _ (basepoint n)).euler

theorem powers (n : ℕ) (hn : 0 < n) :
    Truncated.PowersOf (euler k n) (n+1) := by
  let := connected_base (Unit ⊕ Fin n)
  apply (gysin k _ (basepoint n)).powers n hn (Singular.Sphere.positive k (2*n) (dim_S n))
  obtain ⟨c,h,hcov⟩ := cover (Unit ⊕ Fin n)
  exact Fib.nilpotent (euler k n) c h hcov

section
variable (K : Type) [Field K] (n : ℕ) (hn : 0 < n)

def model : Model K (Lines (Unit ⊕ Fin n)) (Projective.Ring K (n+1)) :=
  (powers K n hn).model Unit

lemma model_grade : (model K n hn).grade = Projective.grade K (n+1) :=
  (powers K n hn).model_grade Unit

lemma model_euler : (model K n hn).embed 2 (euler K n) = (Projective.x K (n+1)).val :=
  (powers K n hn).model_gen Unit

include hn in
lemma euler_ne : euler K n ≠ 0 := by
  intro h
  have he := (powers K n hn).nonzero 1 (by omega)
  rw [h,map_zero,pow_one] at he
  exact he rfl

end
end Monodromy.Projective.PU.Hopf
