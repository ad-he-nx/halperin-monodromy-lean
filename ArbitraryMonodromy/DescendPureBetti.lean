module

public import ArbitraryMonodromy.DescendPureScale

@[expose] public section

/-! Finite support of Koszul homology in internal weight. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

lemma project_support (w : ι → ℤ) (i : ℤ) (x : space F) :
    (Function.support (fun n => project w F i n x)).Finite := by
  induction F generalizing i with
  | nil =>
    apply Set.Finite.subset (weightedHomogeneousComponent_finsupp (w := w) (show S from x))
    intro n hn
    rw [Function.mem_support] at hn
    rw [project] at hn
    by_cases hi : i = 0
    · erw [ite_eq_left hi] at hn
      exact hn
    · erw [ite_eq_right hi] at hn
      exact False.elim (hn rfl)
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    have right := (ih (i-1) y).preimage (f := fun n => n - f.2)
      (fun a _ b _ he => sub_left_inj.mp he)
    apply ((ih i x).union right).subset
    intro n hn
    by_contra hp
    have hx : project w F i n x = 0 := by
      by_contra h
      exact hp (Or.inl h)
    have hy : project w F (i-1) (n-f.2) y = 0 := by
      by_contra h
      exact hp (Or.inr h)
    exact hn (Prod.ext hx hy)

open Filter

lemma project_relations (hf : Homogeneous w F) {x : space F} (hx : d F x = 0)
    {g : S} (hg : g ∈ relations F) :
    project w F i n (act x g) ∈ boundaries w F i n := by
  obtain ⟨H⟩ := null_homotopic hg
  refine ⟨_,projected (H.op x),?_⟩
  change _ = project w F i n (scale F g x)
  rw [← project_d hf,add_sub_cancel_right,← H.equation,hx,map_zero,add_zero]

lemma eventually_boundaries (hf : Homogeneous w F) [FiniteDimensional k (S ⧸ relations F)]
    (i : ℤ) {x : space F} (hx : d F x = 0) :
    ∀ᶠ n in cofinite, ∀ g : S, project w F i n (act x g) ∈ boundaries w F i n := by
  classical
  let b := Module.finBasis k (S ⧸ relations F)
  choose a ha using fun j => Ideal.Quotient.mk_surjective (b j)
  have he : ∀ᶠ n in cofinite, ∀ j, project w F i n (act x (a j)) = 0 :=
    eventually_all.mpr fun j => eventually_cofinite.mpr (project_support w i _)
  filter_upwards [he] with n hn
  intro g
  let g' : S := ∑ j, (b.repr (Ideal.Quotient.mk (relations F) g) j) • a j
  have h : g - g' ∈ relations F := by
    apply Ideal.Quotient.eq.mp
    change _ = Ideal.Quotient.mkₐ k (relations F) g'
    unfold g'
    rw [map_sum]
    simp_rw [map_smul]
    have ha' : ∀ j, Ideal.Quotient.mkₐ k (relations F) (a j) = b j := ha
    simp_rw [ha']
    exact (b.sum_repr _).symm
  have hz : project w F i n (act x g') = 0 := by
    unfold g'
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul,map_smul,hn,smul_zero]
  have hb := project_relations (i := i) (n := n) hf hx h
  rwa [map_sub,map_sub,hz,sub_zero] at hb

/-- Outside finitely many internal weights, all cycles are boundaries.
Finite generation over the polynomial ring reduces the assertion to
finitely many cycles. Their multiples only matter modulo the equations. -/
theorem betti_support [Fintype ι] (_hw : ∀ i, 0 < w i) (hf : Homogeneous w F)
    [FiniteDimensional k (S ⧸ relations F)] (i : ℤ) :
    (Function.support (betti w F i)).Finite := by
  obtain ⟨T,hT⟩ := finite_generators F
  have he : ∀ᶠ n in cofinite, ∀ x : T, ∀ g : S,
      project w F i n (act x.val g) ∈ boundaries w F i n := by
    refine eventually_all.mpr fun x => eventually_boundaries hf i ?_
    change x.val ∈ cycleModule F
    rw [← hT]
    exact Submodule.subset_span x.property
  change {n | ¬betti w F i n = 0}.Finite
  apply eventually_cofinite.mp
  filter_upwards [he] with n hn
  have le : cycles w F i n ≤ boundaries w F i n := by
    intro x hx
    have hc : x ∈ Submodule.span S (T : Set (space F)) := hT.symm ▸ (show x ∈ cycleModule F from hx.2)
    have h : ∀ g : S, project w F i n (act x g) ∈ boundaries w F i n := by
      clear hx
      induction hc using Submodule.span_induction with
      | mem x hx => exact hn ⟨x,hx⟩
      | zero =>
        intro g
        change project w F i n (scale F g 0) ∈ _
        rw [map_zero,map_zero]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        intro g
        change project w F i n (scale F g (x+y)) ∈ _
        rw [map_add,map_add]
        exact Submodule.add_mem _ (hx g) (hy g)
      | smul a x _ hx =>
        intro g
        change project w F i n (scale F g (scale F a x)) ∈ _
        rw [← scale_mul]
        exact hx _
    specialize h 1
    change project w F i n (scale F 1 x) ∈ _ at h
    rwa [scale_one,project_of_mem hx.1] at h
  rw [betti,incoming,le.antisymm (boundaries_le hf),Nat.sub_self]

end Monodromy.Pure
