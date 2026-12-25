module

public import ArbitraryMonodromy.DescendIndecomposables
public import ArbitraryMonodromy.DescendRationalHurewicz
public import ArbitraryMonodromy.SingularDGAForms

@[expose] public section

/-! For a simply connected minimal model the first possible generators
are the dual rational homotopy group. The result uses the cohomology
comparison with the space and imposes no finiteness assumption. -/

noncomputable section
namespace Monodromy.PL.DGA
open Singular.Hurewicz
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X) (n : ℕ)
    {A : DGA ℚ} (h : A.MinimalDifferential)
    (e : ∀ i : ℕ, A.H i ≃ₗ[ℚ] Singular.H ℚ X i)

include e in
lemma below_first (hc : Connected x (n+1)) (i : ℕ) (hi : 0 < i) (hin : i < n+2) :
    Subsingleton (A.H i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
  have := vanish x ℚ j (hc.lower (by omega))
  exact (e (j+1)).injective.subsingleton

include h e

theorem no_generators (hc : Connected x (n+1)) (i : ℕ) (hi : 0 < i) (hin : i < n+2) :
    Subsingleton (A.Q i) := A.trivial_Q i (h.vanish (below_first x n e hc) i hi hin)

def first_generators (hc : Connected x (n+1)) :
    A.Q (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  (h.low (below_first x n e hc) (by omega) (by omega)).trans
    ((e (n+2)).trans (rational x n hc))

theorem generators_rank (hc : Connected x (n+1)) :
    Module.finrank ℚ (A.Q (n+2)) = Module.finrank ℚ (rationalGroup x n) :=
  (first_generators x n h e hc).finrank_eq.trans Subspace.dual_finrank_eq

omit e in
def first_of_forms (cone : ∀ B : DGA ℚ, B.Cone)
    (cmp : ∀ i : ℕ, (forms cone X).H i ≃ₗ[ℚ] Singular.H ℚ X i)
    (f : A.Hom (forms cone X)) (hf : f.QuasiIso) (hc : Connected x (n+1)) :
    A.Q (n+2) ≃ₗ[ℚ] Module.Dual ℚ (rationalGroup x n) :=
  first_generators x n h (fun i => (f.equiv hf i).trans (cmp i)) hc

end Monodromy.PL.DGA
