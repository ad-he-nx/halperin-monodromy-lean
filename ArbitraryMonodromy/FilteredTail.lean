module

public import ArbitraryMonodromy.FilteredFaces

@[expose] public section

/-! Relative cochains for the union of the base faces with indices
i, i+1, ..., p. The full boundary is obtained at i = 0. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

def Tail (i : ℕ) (x : Lift π s n → V) : Prop :=
  ∀ a j, i ≤ j → j ≤ p → (∀ l, (a.θ l).val ≠ j) → x a = 0

def TailExact (i : ℕ) : {n : ℕ} → (Lift π s n → V) → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, Tail i y ∧ d π s V n y = x

lemma tail_zero_iff (x : Lift π s n → V) : Tail 0 x ↔ Relative x := by
  constructor
  · intro hx a ha
    unfold Function.Surjective at ha
    push Not at ha
    obtain ⟨j,hj⟩ := ha
    exact hx a j.val (by omega) (by omega) (fun l h => hj l (Fin.ext h))
  · intro hx a j _ le h
    apply hx a
    intro he
    obtain ⟨l,hl⟩ := he ⟨j,by omega⟩
    exact h l (congrArg Fin.val hl)

lemma tail_exact_iff (x : Lift π s n → V) : TailExact 0 x ↔ RelExact x := by
  cases n with
  | zero => rfl
  | succ n => simp only [TailExact,RelExact,tail_zero_iff]

lemma Tail.sub {x y : Lift π s n → V} (hx : Tail i x) (hy : Tail i y) :
    Tail i (x-y) := by
  intro a j h le hm
  rw [Pi.sub_apply,hx a j h le hm,hy a j h le hm,sub_zero]

lemma Tail.mono {x : Lift π s n → V} (hx : Tail i x) {j : ℕ} (le : i ≤ j) :
    Tail j x :=
  fun a b h => hx a b (le.trans h)

lemma Tail.d_mem {x : Lift π s n → V} (hx : Tail i x) :
    Tail i (d π s V n x) := by
  intro a j h le hm
  rw [d_apply]
  apply Finset.sum_eq_zero
  intro l _
  rw [hx _ j h le (fun v => hm (omitAt n l v)),smul_zero]

lemma tail_split (hi : i ≤ p+1) (x : Lift π t n → V) :
    Tail i x ↔ Tail (i+1) x ∧ subC π t (omitAt p i) V n x = 0 := by
  constructor
  · intro hx
    refine ⟨hx.mono (by omega),?_⟩
    funext a
    exact hx (sub (omitAt p i) a) i le_rfl hi (fun l => omit_miss _)
  · rintro ⟨hx,he⟩ a j h le hm
    rcases h.eq_or_lt with rfl|lt
    · obtain ⟨b,rfl⟩ := lift_away hi a hm
      exact congrFun he b
    · exact hx _ _ lt le hm

lemma Tail.restrict {x : Lift π t n → V} (hx : Tail (i+1) x) :
    Tail i (subC π t (omitAt p i) V n x) := by
  intro a j h le hm
  apply hx _ (j+1) (by omega) (by omega)
  intro l hl
  change (omitAt p i (a.θ l)).val = j+1 at hl
  rw [omit_val] at hl
  have := hm l
  split at hl <;> omega

lemma extend_tail (t : Simplex X (p+1)) (i : ℕ) {x : Lift π (side t i) n → V}
    (hx : Tail i x) : Tail (i+1) (extendSide t i x) := by
  intro a j h le hm
  unfold extendSide
  split
  · next he =>
    let b := he.choose
    have eq : sub (s := t) (omitAt p i) b = a := he.choose_spec
    rw [← eq] at hm
    apply hx b (j-1) (by omega) (by omega)
    intro l hl
    have hv := hm l
    change (omitAt p i (b.θ l)).val ≠ j at hv
    rw [omit_val] at hv
    split at hv <;> omega
  · rfl

end Monodromy.Singular.Lift
