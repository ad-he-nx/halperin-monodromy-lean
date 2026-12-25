module

public import ArbitraryMonodromy.FilteredSullivanOdd
public import ArbitraryMonodromy.SullivanDeletion
public import ArbitraryMonodromy.SullivanComparison

@[expose] public section

/-! From a finite model with a generator filtration and positive Euler characteristic to a complete intersection. -/

noncomputable section
namespace Monodromy.Sullivan
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type u} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
variable {A B : Complex.{u,v} k} {t : ℤ} {I : Ideal (MvPolynomial ι k)}

theorem Deletion.powers (h : Deletion A I) (ha : A.Bounded) :
    ∀ i, ∃ n : ℕ, X i ^ n ∈ I := by
  induction h with
  | done empty => exact fun i => ⟨1,by rw [pow_one]; exact empty i⟩
  | even G ht par P _ ih =>
    intro i
    exact nilpotent_lift (P.nilpotent (by omega) ha) (ih (G.even par ha) i)
  | odd G ht par minimal _ ih => exact ih (G.odd par ht minimal ha)

open Monodromy.Pure
variable {F : List (MvPolynomial ι k × ℤ)} {w : ι → ℤ}
    {P : Perturbation w F}

theorem finite_pure [Fintype ι] (H : Weights w F)
    (tower : Deletion (Complex.ofPerturbation P) (relations F))
    (finite : (Function.support P.β).Finite) : Full F := by
  choose e he using tower.powers (Complex.bounded_of_support P H.positive finite)
  exact ⟨e,he⟩

open Singular Singular.Fib
variable {Y : Type v} [TopologicalSpace Y]

/-- A finite polynomial–exterior model with the graded cohomology comparison
and the generator quotients of a simply connected minimal model.
The two finiteness conditions on the pure quotient and its cohomology
are consequences of the generator argument. -/
structure Data (k : Type u) [Field k] (Y : Type v) [TopologicalSpace Y] where
  vars : Type u
  fintype : Fintype vars
  weights : vars → ℤ
  equations : List (MvPolynomial vars k × ℤ)
  degrees : Weights weights equations
  model : Perturbation weights equations
  comparison : Pure.Comparison model Y
  tower : Deletion (Complex.ofPerturbation model) (relations equations)

namespace Data
variable (M : Data k Y)
local instance : Fintype M.vars := M.fintype

theorem finite_quotient (finite : (Function.support (numbers k Y)).Finite) :
    Full M.equations := by
  rw [M.comparison.numbers_eq M.degrees] at finite
  exact finite_pure M.degrees M.tower finite

def presentation (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) :
    Model k Y (MvPolynomial M.vars k ⧸ relations M.equations) :=
  M.comparison.model M.degrees (M.finite_quotient finite) pos

theorem structure_theorem (finite : (Function.support (numbers k Y)).Finite)
    (pos : 0 < euler (numbers k Y)) :
    WeightedCI (M.presentation finite pos).grade ∧
      ∀ i, Odd i → (M.presentation finite pos).grade i = ⊥ :=
  ⟨M.comparison.weighted M.degrees (M.finite_quotient finite) pos,
    M.comparison.even M.degrees (M.finite_quotient finite) pos⟩

end Data


end Monodromy.Sullivan
