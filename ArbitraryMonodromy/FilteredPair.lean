module

public import ArbitraryMonodromy.FilteredSequence
public import ArbitraryMonodromy.PageCups

@[expose] public section

/-! Pairing of filtered complexes. The two integers indexing the cup
product are the total degrees of its two inputs. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

structure Pair (A D G : Filtered.{u,v} k) where
  cup : ℤ → ℤ → A.C →ₗ[k] D.C →ₗ[k] G.C
  product : ∀ {p q m n x y}, x ∈ A.F p m → y ∈ D.F q n →
    cup m n x y ∈ G.F (p+q) (m+n)
  leibniz : ∀ {p q m n x y}, x ∈ A.F p m → y ∈ D.F q n →
    G.d (cup m n x y) = cup (m+1) n (A.d x) y + Serre.sign k m • cup m (n+1) x (D.d y)

end Monodromy.Filtered
