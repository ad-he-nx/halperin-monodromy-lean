module

public import ArbitraryMonodromy.FilteredSequence

@[expose] public section

/-! First-quadrant filtered complexes and their abutment. An abstract
description of cohomology permits comparison with external quotient
models without imposing any assumption on spectral-sequence convergence. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable (A : Filtered.{u,v} k)

structure Bounded : Prop where
  full : ∀ {p n}, p ≤ 0 → A.F p n = A.F 0 n
  zero : ∀ {p n}, n < p → A.F p n = ⊥

def cycles (n : ℤ) := A.F 0 n ⊓ LinearMap.ker A.d

structure Abutment (n : ℤ) (T : ModuleCat.{v} k) where
  proj : A.cycles n →ₗ[k] T
  surj : Function.Surjective proj
  exact : ∀ x, proj x = 0 ↔ ∃ z ∈ A.F 0 (n-1), A.d z = x.val

end Monodromy.Filtered
