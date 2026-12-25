module

public import ArbitraryMonodromy.Sample

@[expose] public section

/-! Taking a linear return of the finite averages. The family of subgroups
need only eventually contain each fixed element. The matrix entries descend
to each finite quotient. Each polynomial in the entries descends eventually. -/

namespace Monodromy.Spread
open Module Filter Transfer
universe u v w z
variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Type w} [CommRing A] [Algebra k A]
    {β : Type*} [Fintype β] {τ : Type z} {l : Filter τ} {σ : τ → Finset k}
    (P : GradedAction k G A) (b : Basis β k A) (S : ∀ i, Sample G (σ i))

noncomputable def entry (i j : β) : G → k := fun g => b.coord i (P.rep g (b j))

theorem eventual_entry (lim : Tendsto σ l atTop)
    (mat : ∀ t i j, (S t).Defined (entry P b i j)) (x : A) (φ : Dual k A) :
    ∀ᶠ t in l, (S t).Defined (fun g => φ (P.rep g x)) := by
  let f := fun j i => (fun _ : G => b.coord j x * φ (b i)) * entry P b i j
  have he : (fun g => φ (P.rep g x)) = ∑ j, ∑ i, f j i := by
    funext g
    conv => lhs; rw [← b.sum_repr x, map_sum, map_sum]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul, smul_eq_mul, Finset.sum_apply]
    conv => lhs; rw [← b.sum_repr (P.rep g (b j)), map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, entry, Pi.mul_apply, Basis.coord_apply, map_smul, smul_eq_mul]
    ring
  rw [he]
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun i =>
    lim.eventually (eventually_contains (b.coord j x * φ (b i)))] with t ht
  exact Sample.Defined.sum _ _ fun j => Sample.Defined.sum _ _ fun i =>
    ((S t).const (ht j i)).mul (mat t i j)

lemma eventual_functions (lim : Tendsto σ l atTop)
    (mat : ∀ t i j, (S t).Defined (entry P b i j)) (f : G → k) (hf : f ∈ P.functions) :
    ∀ᶠ t in l, (S t).Defined f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨x,φ,rfl | rfl⟩ := hf
    · exact eventual_entry P b S lim mat x φ
    · exact (eventual_entry P b S lim mat x φ).mono fun _ h => h.inv
  | algebraMap a =>
    filter_upwards [lim.eventually (eventually_contains a)] with t ht
    exact (S t).const ht
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with t h h'
    exact h.add h'
  | mul f g _ _ hf hg =>
    filter_upwards [hf,hg] with t h h'
    exact h.mul h'

theorem integral_of_samples [l.NeBot] (lim : Tendsto σ l atTop)
    (mat : ∀ t i j, (S t).Defined (entry P b i j))
    (cover : ∀ g, ∀ᶠ t in l, g ∈ (S t).H) : Nonempty (Reynolds P) := by
  obtain ⟨r⟩ := (along lim).has_return
  let avg := fun f => r.get fun i => (S i).avg f
  have ok := eventual_functions P b S lim mat
  refine ⟨⟨avg,?_,?_,?_,?_⟩⟩
  · intro a
    unfold avg
    simp only [Sample.avg_const]
    exact r.send_get a
  · intro f hf g hg
    unfold avg
    rw [← map_add]
    apply r.agrees
    filter_upwards [ok f hf, ok g hg] with t h h'
    exact (S t).avg_add h h'
  · intro c f hf
    unfold avg
    rw [← r.scalar]
    apply r.agrees
    filter_upwards [lim.eventually (eventually_contains c), ok f hf] with t h h'
    exact (S t).avg_smul h h'
  · intro f hf g
    apply r.agrees
    filter_upwards [cover g, ok f hf] with t ht h
    exact (S t).avg_left h g ht

end Monodromy.Spread
