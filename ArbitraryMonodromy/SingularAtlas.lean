module

public import ArbitraryMonodromy.SingularProgress

@[expose] public section

/-! Compact parameter spaces admit a time subdivision on which lifts
can be advanced using a finite family of bundle charts. Lifting all
truncated paths simultaneously supplies an actual homotopy lift. -/

noncomputable section
namespace Monodromy.Singular.Fib.Atlas
open Set
open Bundle (Trivialization)
open scoped unitInterval
universe u v w z

variable {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {F : Type u} [TopologicalSpace F] {A : Type z} [TopologicalSpace A]
    {π : C(Y,X)} (atlas : Atlas π F)

include atlas in
lemma slab [CompactSpace A] [NormalSpace A] (G : C(I × A,X)) (f : C(A,Y)) (t : I) :
    ∃ V : Set I, IsOpen V ∧ t ∈ V ∧
      ∀ a b, a ≤ b → Icc a b ⊆ V →
        Reached π G f (ContinuousMap.const A a) →
        Reached π G f (ContinuousMap.const A b) := by
  classical
  let e (x : A) := atlas.chart (G (t,x))
  choose V U opV opU ht hx good using fun x : A =>
    isOpen_prod_iff.mp ((e x).open_baseSet.preimage G.continuous) t x (atlas.mem (G (t,x)))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U opU
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  let W := ⋂ j : s, V j.val
  have hw : IsOpen W := isOpen_iInter_of_finite (fun j => opV j.val)
  refine ⟨W,hw,mem_iInter.mpr (fun j => ht j.val),?_⟩
  intro a b hab sub start
  apply start.interval hab (fun j : s => e j.val) (fun j => U j.val) (fun j => opU j.val)
  · intro x _
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨hi,hx⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  · intro j u hu x hx
    exact good j.val (show (u,x) ∈ V j.val ×ˢ U j.val from
      ⟨mem_iInter.mp (sub hu) j,hx⟩)

include atlas in
theorem reach [CompactSpace A] [NormalSpace A] (G : C(I × A,X)) (f : C(A,Y))
    (hf : ∀ a, π (f a) = G (0,a)) : Reached π G f (ContinuousMap.const A 1) := by
  choose V op mem advance using atlas.slab G f
  obtain ⟨t,t₀,mono,⟨n,done⟩,step⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op
      (fun a _ => mem_iUnion.mpr ⟨a,mem a⟩)
  have he (m : ℕ) : Reached π G f (ContinuousMap.const A (t m)) := by
    induction m with
    | zero =>
      rw [t₀]
      exact ⟨f,hf,fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨a,ha⟩ := step m
      exact advance a _ _ (mono (Nat.le_succ m)) ha ih
  simpa only [done n le_rfl] using he n

include atlas in
theorem liftsOver (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] :
    LiftsOver π A := by
  intro f G hf
  let H : C(I × (I × A),X) := ⟨fun p => G (min p.1 p.2.1,p.2.2),by fun_prop⟩
  let g : C(I × A,Y) := ⟨fun p => f p.2,by fun_prop⟩
  have hg (p : I × A) : π (g p) = H (0,p) := by
    change π (f p.2) = G (min 0 p.1,p.2)
    rw [min_eq_left (show 0 ≤ p.1 from unitInterval.nonneg _),hf]
  obtain ⟨L,proj,fixed⟩ := atlas.reach H g hg
  refine ⟨L,fun a => fixed (0,a) ?_,fun t a => ?_⟩
  · intro t
    change G (min t 0,a) = G (min 0 0,a)
    rw [min_eq_right (show 0 ≤ t from unitInterval.nonneg _),min_self]
  · have e := proj (t,a)
    change π (L (t,a)) = G (min 1 t,a) at e
    rwa [min_eq_right (show t ≤ 1 from unitInterval.le_one _)] at e

include atlas in
theorem disk : DiskLifting π := fun n => atlas.liftsOver (Cube n)

end Monodromy.Singular.Fib.Atlas
