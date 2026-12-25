module

public import ArbitraryMonodromy.SampleLimit

@[expose] public section

/-! Reduction is multiplicative on matrices whose entries belong to the
chosen subring. This holds pointwise even for matrices depending on t. -/

noncomputable section
namespace Monodromy.Spread
open Filter Module Transfer
universe u v w z b
variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Type w} [CommRing A] [Algebra k A]
    {β : Type*} [Fintype β] {τ : Type z} {l : Filter τ} {σ : τ → Finset k}
    {B : τ → Type b} [∀ t, CommRing (B t)] [∀ t, Algebra (K (σ t)) (B t)]
    {lim : Tendsto σ l atTop} (P : GradedAction k G A)
    (M : Frame (along lim) A B β) (W : ∀ t, ℤ → Submodule (K (σ t)) (B t))

omit [Fintype β] in
lemma reduce_sum {t : Finset k} (f : β → k) (s : Finset β) (h : ∀ i, f i ∈ R t) :
    scalar t (∑ i ∈ s, f i) = ∑ i ∈ s, scalar t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact (scalars k).zero t
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, plus (h x) ((R t).sum_mem fun i _ => h i), ih]

lemma entry_mul (a : Basis β k A) (f g : Module.End k A) (i j : β) :
    a.coord i ((f*g) (a j)) = ∑ r, a.coord r (g (a j)) * a.coord i (f (a r)) := by
  rw [mul_apply_eq_comp]
  conv => lhs; rw [← a.sum_repr (g (a j)), map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, Basis.coord_apply]

def admissible (t : τ) (f : Module.End k A) : Prop :=
  (∀ i j, M.src.coord i (f (M.src j)) ∈ R (σ t)) ∧ Preserves (W t) (M.lin t f)

lemma reduce_entry (t : τ) (f : Module.End k A) (i j : β) :
    (M.tgt t).coord i (M.lin t f (M.tgt t j)) = scalar (σ t) (M.src.coord i (f (M.src j))) := by
  rw [Frame.lin, Basis.constr_basis]
  exact M.coord t _ i

lemma reduce_one (t : τ) : M.lin t 1 = 1 := by
  apply (M.tgt t).ext
  intro i
  rw [Frame.lin, Basis.constr_basis, one_apply_eq_self, one_apply_eq_self, M.basis]

variable {M W} {t : τ} {f g : Module.End k A}

lemma admissible.product (hf : admissible M W t f) (hg : admissible M W t g) :
    M.lin t (f*g) = M.lin t f * M.lin t g := by
  apply (M.tgt t).ext
  intro j
  apply (M.tgt t).equivFun.injective
  funext i
  change (M.tgt t).coord i _ = (M.tgt t).coord i _
  rw [reduce_entry, entry_mul, entry_mul, reduce_sum _ _ (fun r =>
    (R (σ t)).mul_mem (hg.1 r j) (hf.1 i r))]
  apply Finset.sum_congr rfl
  intro r _
  rw [reduce_entry, reduce_entry, times (hg.1 r j) (hf.1 i r)]

lemma admissible.mul (hf : admissible M W t f) (hg : admissible M W t g) :
    admissible M W t (f*g) := by
  constructor
  · intro i j
    rw [entry_mul]
    exact (R (σ t)).sum_mem fun r _ => (R (σ t)).mul_mem (hg.1 r j) (hf.1 i r)
  · rw [hf.product hg]
    exact hf.2.comp hg.2

lemma admissible.one : admissible M W t 1 := by
  classical
  constructor
  · intro i j
    rw [one_apply_eq_self, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split
    · exact (R (σ t)).one_mem
    · exact (R (σ t)).zero_mem
  · rw [reduce_one]
    exact ⟨fun _ _ => rfl, fun d x hx => by rw [sub_zero]; exact hx⟩

end Monodromy.Spread
