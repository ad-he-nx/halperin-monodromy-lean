module

public import ArbitraryMonodromy.PowerPresentation

@[expose] public section

/-!
End-to-end instance with no branch, group, dimension or presentation
hypotheses beyond the numerical conditions on truncated powers. Only
the support and coefficient pairing facts about the pages are supplied.
-/

noncomputable section
namespace Monodromy.Powers
open MvPolynomial Module Transfer Filter
universe u v z r
variable {ι : Type*} [Fintype ι] {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {n : ι → ℕ} {s : ℤ}

def representative (k : Type*) [Field k] (m : Box n) : MvPolynomial ι k := monomial m.val 1
def degree (w : ι → ℤ) (m : Box n) : ℤ := Finsupp.weight w m.val

lemma adapted (k : Type*) [Field k] (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i) :
    ∃ B : Basis (Box n) k (MvPolynomial ι k ⧸ ideal k n),
      ⇑B = Hilbert.family (ideal k n) (representative k) ∧
      Adapted B (degree w) (piece w (ideal k n)) := by
  let := Fintype.ofFinite (Box n)
  obtain ⟨_, _, _, P⟩ := presentation k hw hn
  apply Hilbert.adapted_basis P.graded
  · intro j; exact isWeightedHomogeneous_monomial _ _ _ rfl
  · exact span k n
  · exact independent k n

omit [Fintype ι] in
lemma equations_at (l : List ι) (n : ι → ℕ) (t : Finset k) :
    (equations k n l).map (Spread.pol t) = equations (Spread.K t) n l := by
  rw [equations, equations, List.map_map]
  apply List.map_congr_left
  intro i _
  simpa only [Function.comp_apply, map_pow, map_X] using
    Spread.pol_map t ((X i : MvPolynomial ι (Spread.R t)) ^ n i)

theorem rational_split [CharZero k] (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i) (hs : 0 < s) :
    Nonempty (Splitting (piece w (ideal k n)) s) := by
  let := Fintype.ofFinite (Box n)
  let l := (Finset.univ : Finset ι).toList
  have all : ∀ i, i ∈ l := by simp [l]
  have src : ∃ B : Basis (Box n) k (S ⧸ Ideal.ofList (equations k n l)),
      ⇑B = Hilbert.family (Ideal.ofList (equations k n l)) (representative k) ∧
      Adapted B (degree w) (piece w (Ideal.ofList (equations k n l))) := by
    rw [ideal_eq _ _ all]
    exact adapted k hw hn
  obtain ⟨A, eq, ad⟩ := src
  rw [← ideal_eq k n all]
  apply Spread.from_models A eq ad
  filter_upwards [Spread.large (k := k) (∏ i, n i)] with t ht
  have reps : Spread.pol t ∘ (representative k (n := n)) = representative (Spread.K t) := by
    funext j
    exact Spread.mono t _
  unfold Spread.Good Spread.fibre Spread.idealAt
  rw [equations_at, ideal_eq _ _ all, reps]
  exact ⟨adapted _ hw hn, finite_split (Spread.prime t) hw hn ht hs⟩

variable {C : Type v} {G : Type z} [Group G] {E : Pages.Family.{u,v,r} k C}

theorem rational_collapse [CharZero k] (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i)
    (act : GradedAction k G (S ⧸ ideal k n)) (gr : act.grade = piece w (ideal k n))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E := by
  apply Pages.collapse support pairs
  intro s hs _
  obtain ⟨R⟩ := rational_split (k := k) hw hn hs
  exact Splitting.split act (gr.symm ▸ R)

theorem prime_collapse [Finite k] (p : ℕ) [CharP k p] [Fact p.Prime]
    (hw : ∀ i, 0 < w i) (hn : ∀ i, 1 < n i) (bound : ∏ i, n i < p)
    (act : GradedAction k G (S ⧸ ideal k n)) (gr : act.grade = piece w (ideal k n))
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E act.data) : Pages.Collapse E := by
  apply Pages.collapse support pairs
  intro s hs _
  obtain ⟨R⟩ := finite_split (k := k) p hw hn bound hs
  exact Splitting.split act (gr.symm ▸ R)

end Monodromy.Powers
