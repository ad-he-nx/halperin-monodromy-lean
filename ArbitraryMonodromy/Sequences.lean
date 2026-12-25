module

public import ArbitraryMonodromy.LemmaFour

@[expose] public section

/-! Working from a homogeneous regular sequence as supplied by the
definition of a complete intersection. The degrees and ordering are derived.
A linear term in the ideal is detected in one of the displayed equations. -/

namespace Monodromy
open MvPolynomial
variable {ι k : Type*} [Field k]
local notation "S" => MvPolynomial ι k
variable {w : ι → ℤ} {F L : List (MvPolynomial ι k)} {J : Ideal (MvPolynomial ι k)}

structure RegularList (w : ι → ℤ) (F : List S) : Prop where
  positive : ∀ i, 0 < w i
  proper : Ideal.ofList F ≠ ⊤
  homogeneous : ∀ f ∈ F, ∃ d : ℤ, IsWeightedHomogeneous w f d
  regular : RegularTail ⊥ F

lemma RegularTail.permute (hw : ∀ i, 0 < w i) (hJ : GradedIdeal w J)
    (degree : ∀ f ∈ F, ∃ d, 0 < d ∧ IsWeightedHomogeneous w f d)
    (reg : RegularTail J F) (e : F.Perm L) : RegularTail J L := by
  induction e generalizing J with
  | nil => exact reg
  | cons x _ ih =>
    obtain ⟨d,_,hx⟩ := degree x (List.mem_cons_self ..)
    exact ⟨reg.1, ih (hJ.cut hx) (fun f hf => degree f (List.mem_cons_of_mem _ hf)) reg.2⟩
  | swap x y l =>
    exact RegularTail.front (l := [y]) hw hJ
      (fun z hz => degree z (by simp at hz; simp [hz])) reg
  | trans p _ ih ih' =>
    exact ih' hJ (fun f hf => degree f (p.mem_iff.mpr hf)) (ih hJ degree reg)

lemma ofList_perm (e : F.Perm L) : Ideal.ofList F = Ideal.ofList L := by
  unfold Ideal.ofList
  congr 1
  exact Set.ext fun _ => e.mem_iff

namespace RegularList

lemma of_regular (hw : ∀ i, 0 < w i)
    (hom : ∀ f ∈ F, ∃ d : ℤ, IsWeightedHomogeneous w f d)
    (reg : RingTheory.Sequence.IsRegular S F) : RegularList w F := by
  refine ⟨hw,?_,hom,RegularTail.of_weak reg.toIsWeaklyRegular⟩
  intro e
  apply reg.top_ne_smul
  change (⊤ : Ideal S) = Ideal.ofList F * ⊤
  rw [Ideal.mul_top, e]

lemma nonzero (H : RegularList w F) (x) (hx : x ∈ F) : x ≠ 0 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have reg := H.regular
  rw [RegularTail.append, joinList, sup_bot_eq] at reg
  intro e
  have h : (1 : S) ∈ Ideal.ofList l := reg.2.1 1 (by simp [e])
  apply H.proper
  rw [Ideal.ofList_append, (Ideal.eq_top_iff_one _).mpr h, top_sup_eq]

lemma degree (H : RegularList w F) (x) (hx : x ∈ F) :
    0 < wt w x ∧ IsWeightedHomogeneous w x (wt w x) := by
  obtain ⟨d,hd⟩ := H.homogeneous x hx
  rw [wt_eq (H.nonzero _ hx) hd]
  refine ⟨?_,hd⟩
  by_contra! h
  have he : x = C (x.coeff 0) := by
    refine hd.eq_monomial_of_unique_weight (d₀ := 0) ?_
    intro a ha
    by_contra hn
    exact (weight_pos H.positive hn).not_ge (ha.trans_le h)
  have hc : x.coeff 0 ≠ 0 := by
    intro hz
    exact H.nonzero _ hx (he.trans ((congrArg C hz).trans (map_zero _)))
  have unit : IsUnit x := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C
  exact H.proper ((Ideal.ofList F).eq_top_of_isUnit_mem (Ideal.subset_span hx) unit)

lemma permute (H : RegularList w F) (e : F.Perm L) : RegularList w L :=
  ⟨H.positive, by rw [← ofList_perm e]; exact H.proper,
    fun x hx => H.homogeneous x (e.mem_iff.mpr hx),
    H.regular.permute H.positive (graded_bot _) (fun x hx => ⟨_,H.degree x hx⟩) e⟩

theorem sort (H : RegularList w F) (mi : Minimal (Ideal.ofList F)) :
    ∃ L, L.length = F.length ∧ Presentation w (Ideal.ofList F) L := by
  let cmp := fun a b : S => decide (wt w a ≤ wt w b)
  have perm := List.mergeSort_perm F cmp
  have reg := H.permute perm.symm
  have ord : (F.mergeSort cmp).Pairwise (fun a b => wt w a ≤ wt w b) := by
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le := cmp) ?_ ?_ F)
    · exact fun h => of_decide_eq_true h
    · simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    · simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using
        (fun a b : S => le_total (wt w a) (wt w b))
  exact ⟨_, perm.length_eq, H.positive, H.proper, mi, ofList_perm perm,
    ⟨fun x hx => (reg.degree x hx).2, fun x hx => (reg.degree x hx).1, ord⟩, reg.regular.weak⟩

lemma linear (H : RegularList w F) (h : ¬ Minimal (Ideal.ofList F)) :
    ∃ f ∈ F, ∃ i, f.coeff (Finsupp.single i 1) ≠ 0 := by
  by_contra! hn
  apply h
  intro x hx i
  rw [← Spread.first_jet]
  suffices constantCoeff x = 0 ∧ constantCoeff (pderiv i x) = 0 from this.2
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨pos, hom⟩ := H.degree y hy
    refine ⟨?_, by rw [Spread.first_jet, hn y hy]⟩
    rw [constantCoeff_eq]
    by_contra e
    have := hom e
    rw [map_zero] at this
    exact pos.ne this
  | zero => simp
  | add y z _ _ hy hz => simp [hy.1, hy.2, hz.1, hz.2]
  | smul a y _ hy => simp [smul_eq_mul, hy.1, hy.2]

end RegularList
end Monodromy
