module

public import ArbitraryMonodromy.IntegralMatrices

@[expose] public section

/-! Specialize on a subgroup large enough to contain any chosen finite set
of monodromy elements once the subring has been enlarged sufficiently. -/

noncomputable section
namespace Monodromy.Spread
open Filter Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Type w} [CommRing A] [Algebra k A]
    {β : Type*} [Fintype β] {τ : Type z} {l : Filter τ} {σ : τ → Finset k}
    {B : τ → Type b} [∀ t, CommRing (B t)] [∀ t, Algebra (K (σ t)) (B t)]
    {lim : Tendsto σ l atTop} (P : GradedAction k G A)
    (M : Frame (along lim) A B β) (W : ∀ t, ℤ → Submodule (K (σ t)) (B t))

def subgroup (t : τ) : Subgroup G where
  carrier := {g | admissible M W t (P.rep g) ∧ admissible M W t (P.rep g⁻¹)}
  one_mem' := by
    simp only [Set.mem_ofPred, inv_one, map_one, and_self]
    exact admissible.one
  mul_mem' := by
    intro g h hg hh
    simp only [Set.mem_ofPred, mul_inv_rev, map_mul]
    exact ⟨hg.1.mul hh.1, hh.2.mul hg.2⟩
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred, inv_inv]
    exact ⟨hg.2,hg.1⟩

def specialized (t : τ) : GradedAction (K (σ t)) (subgroup P M W t) (B t) where
  rep := {
    toFun g := M.lin t (P.rep g.val)
    map_one' := by rw [Subgroup.coe_one, map_one, reduce_one]
    map_mul' := fun g h => by
      rw [Subgroup.coe_mul, map_mul]
      exact g.property.1.product h.property.1
  }
  grade := W t
  mul := fun g => g.property.1.2.mul
  stable := fun g d x hx => by simpa using g.property.1.2.shift d x hx

theorem cover {δ : β → ℤ} (C : Compatible M δ P.grade W) (g : G) :
    ∀ᶠ t in l, g ∈ subgroup P M W t := by
  have ha (a : G) : ∀ᶠ t in l, admissible M W t (P.rep a) := by
    have hg : Preserves P.grade (P.rep a) :=
      ⟨P.mul a, fun d x hx => by rw [sub_zero]; exact P.stable a d x hx⟩
    filter_upwards [C.preserves hg, eventually_all.mpr fun i => eventually_all.mpr
      fun j => lim.eventually (eventually_contains (entry P M.src i j a))] with t hp he
    exact ⟨he,hp⟩
  exact (ha g).and (ha g⁻¹)

theorem sample_reynolds [l.NeBot] {δ : β → ℤ} (C : Compatible M δ P.grade W)
    (ord : ∀ t, (Nat.card (subgroup P M W t ⧸ (specialized P M W t).kernel) : K (σ t)) ≠ 0) :
    Nonempty (Reynolds P) := by
  have fin (t : τ) : Finite (subgroup P M W t ⧸ (specialized P M W t).kernel) := by
    have := Module.Finite.of_basis (M.tgt t)
    exact (specialized P M W t).finite_image
  let S : ∀ t, Sample G (σ t) := fun t =>
    ⟨subgroup P M W t, (specialized P M W t).kernel, inferInstance, fin t, ord t⟩
  apply integral_of_samples P M.src S lim _ (cover P M W C)
  intro t i j
  refine ⟨fun g => g.property.1.1 i j, ?_⟩
  intro g h e
  let Q := specialized P M W t
  have eq : Q.rep g = Q.rep h := by
    have h' : Q.rep.asGroupHom g = Q.rep.asGroupHom h :=
      congrArg (QuotientGroup.kerLift Q.rep.asGroupHom) e
    exact congrArg Units.val h'
  have red (a : (S t).H) :
      (M.tgt t).coord i (Q.rep a (M.tgt t j)) = scalar (σ t) (entry P M.src i j a.val) :=
    reduce_entry _ _ _ _ _
  rw [← red, ← red, eq]

end Monodromy.Spread
