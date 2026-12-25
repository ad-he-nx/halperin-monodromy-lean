module

public import ArbitraryMonodromy.FilteredLiftExact

@[expose] public section

/-! A union of the final i faces, nonempty but not the full boundary,
has acyclic relative cochains. This follows by successively imposing
one further vanishing condition on a primitive. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

lemma adjust_primitive (hi : i ≤ p+1) {y : Lift π t n → V} (hy : Tail (i+1) y)
    (he : TailExact i (subC π t (omitAt p i) V n y)) :
    TailExact i (d π t V n y) := by
  cases n with
  | zero => exact ⟨y,(tail_split hi _).mpr ⟨hy,he⟩,rfl⟩
  | succ n =>
    obtain ⟨z,hz,hzy⟩ := he
    refine ⟨y-d π t V n (extendSide t i z),?_,by rw [map_sub,d_d,sub_zero]⟩
    exact (tail_split hi _).mpr
      ⟨hy.sub (extend_tail t i hz).d_mem,by rw [map_sub,sub_d,sub_extend,hzy,sub_self]⟩

theorem FaceIso.acyclic (h : FaceIso π V) (hp : i ≤ p) (hi : 0 < i)
    {x : Lift π s n → V} (hx : Tail i x) (hd : d π s V n x = 0) :
    TailExact i x := by
  induction p generalizing n i with
  | zero => omega
  | succ p lower =>
    induction hp using Nat.decreasingInduction with
    | self =>
      exact h.one_side hd (((tail_split le_rfl _).mp hx).2)
    | of_succ j hj fewer =>
      obtain ⟨ht,he⟩ := (tail_split (by omega : j ≤ p+1) _).mp hx
      have hy := fewer (by omega) ht
      cases n with
      | zero => exact hy
      | succ n =>
        obtain ⟨y,hy,rfl⟩ := hy
        refine adjust_primitive (by omega) hy (lower (by omega) hi hy.restrict ?_)
        rw [← sub_d,he]

/-- Every relative cocycle in positive degree has a primitive
vanishing on all faces other than the first. -/
theorem FaceIso.primitive (h : FaceIso π V) {z : Lift π t (n+1) → V} (hz : RelClosed z) :
    ∃ y, Tail 1 y ∧ d π t V n y = z :=
  h.acyclic (by omega) (by decide : 0 < 1)
    (((tail_zero_iff z).mpr hz.1).mono (by decide)) hz.2

lemma first_relative {y : Lift π t n → V} (hy : Tail 1 y) :
    Relative (subC π t (omitAt p 0) V n y) :=
  (tail_zero_iff _).mp (Tail.restrict (i := 0) hy)

lemma first_closed {y : Lift π t n → V} (hy : Tail 1 y) (hd : Relative (d π t V n y)) :
    RelClosed (subC π t (omitAt p 0) V n y) := by
  refine ⟨first_relative hy,?_⟩
  rw [← sub_d]
  exact ((tail_split (Nat.zero_le _) _).mp ((tail_zero_iff _).mpr hd)).2

theorem FaceIso.connecting (h : FaceIso π V) {y : Lift π t n → V} (hy : Tail 1 y) :
    RelExact (d π t V n y) ↔ RelExact (subC π t (omitAt p 0) V n y) := by
  constructor
  · rintro ⟨z,hz,hzy⟩
    have hz' := (tail_split (Nat.zero_le _) _).mp ((tail_zero_iff _).mpr hz)
    have he := h.acyclic (by omega) (by decide : 0 < 1) (hy.sub hz'.1)
      (by rw [map_sub,hzy,sub_self])
    have eq : subC π t (omitAt p 0) V n (y-z) = subC π t (omitAt p 0) V n y := by
      rw [map_sub,hz'.2,sub_zero]
    rw [← eq]
    cases n with
    | zero => exact (congrArg (subC π t (omitAt p 0) V 0)
        (show y-z = 0 from he)).trans (map_zero _)
    | succ n =>
      obtain ⟨w,hw,hwz⟩ := he
      exact ⟨_,first_relative hw,by rw [← sub_d,hwz]⟩
  · intro he
    exact (tail_exact_iff _).mp
      (adjust_primitive (Nat.zero_le _) hy ((tail_exact_iff _).mpr he))

end Monodromy.Singular.Lift
