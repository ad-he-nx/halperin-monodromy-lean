module

public import ArbitraryMonodromy.ProjectionCore

@[expose] public section

/-! Restriction to one nondegenerate projected simplex. The kernel is a subcomplex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

open Filtered
variable {p : ℕ} (π : ContinuousMap Y X) {L : System k X}
    {x y z : (complex k π L).C} {t : ℤ}
local notation "A" => complex k π L

abbrev Cell (X : Type v) [TopologicalSpace X] (p : ℕ) :=
  {σ : Simplex X p // ExactDim σ p}

def overCell (s : Cell X p) (σ : Simplex Y n) : Prop :=
  ∃ θ : Fin (n+1) →o Fin (p+1), π.comp σ = s.val.comp (onDelta θ)

lemma overCell.face {s : Cell X p} {σ : Simplex Y n} (h : overCell π s σ)
    (f : Fin (a+1) →o Fin (n+1)) : overCell π s (σ.comp (onDelta f)) := by
  obtain ⟨θ,hθ⟩ := h
  refine ⟨θ.comp f,?_⟩
  rw [onDelta_comp,← ContinuousMap.comp_assoc,hθ,ContinuousMap.comp_assoc]

def coreOf {σ : Simplex Y n} (h : ExactDim (π.comp σ) p) : Cell X p :=
  ⟨h.1.choose,h.target h.1.choose_spec.choose_spec⟩

lemma coreOver {σ : Simplex Y n} (h : ExactDim (π.comp σ) p) :
    overCell π (coreOf π h) σ := h.1.choose_spec

lemma core_eq {σ : Simplex Y n} (h : ExactDim (π.comp σ) p) {s : Cell X p}
    (hs : overCell π s σ) : coreOf π h = s := by
  obtain ⟨_,he⟩ := coreOver π h
  obtain ⟨_,he'⟩ := hs
  exact Subtype.ext (h.unique he he').1

def vanishing (s : Cell X p) (L : System k X) : Submodule k (complex k π L).C where
  carrier := {x | ∀ n (σ : Simplex Y n), overCell π s σ →
    (show Cochains ((pullback π).obj L) n from x n) σ = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {x y} hx hy n σ h := by
    exact (congrArg₂ (· + ·) (hx n σ h) (hy n σ h)).trans (zero_add _)
  smul_mem' r x hx n σ h := (congrArg (r • ·) (hx n σ h)).trans (smul_zero r)

variable {π} {s : Cell X p}

lemma vanish_d (hx : x ∈ vanishing π s L) : (A).d x ∈ vanishing π s L := by
  intro j σ hs
  cases j with
  | zero => rfl
  | succ n =>
    let M := (pullback π).obj L
    change (show Cochains M (n+1) from (data k Y).d n M (x n)) σ = 0
    have d : (data k Y).d n M (x n) = ∑ i ∈ Finset.range (n+2),
        (-1 : k)^i • pull M (SimplexData.omitAt n i) (x n) := (data k Y).d_apply n M (x n)
    change (LinearMap.proj σ : Cochains M (n+1) →ₗ[k] _) ((data k Y).d n M (x n)) = 0
    erw [d,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    let f := SimplexData.omitAt n i
    change (-1 : k)^i • (M.map (edge σ (onDelta f (first n)) (first (n+1)))).hom
      ((show Cochains M n from x n) (σ.comp (onDelta f))) = 0
    erw [hx n _ (hs.face π f),map_zero,smul_zero]

lemma vanish_iff (hx : x ∈ (A).F p t) :
    x ∈ (A).F ((p : ℤ)+1) t ↔ ∀ s : Cell X p, x ∈ vanishing π s L := by
  constructor
  · rintro h s n σ ⟨f,e⟩
    exact ((mem_F π).mp h n).1 σ p (by omega) ⟨s.val,f,e⟩
  · intro h
    refine (mem_F π).mpr fun n => ⟨?_,((mem_F π).mp hx n).2⟩
    intro σ m lt hf
    by_cases small : ∃ r < p, Factors (π.comp σ) r
    · obtain ⟨r,hr,he⟩ := small
      exact ((mem_F π).mp hx n).1 σ r (by omega) he
    have hm : m = p := by
      by_contra hn
      exact small ⟨m,by omega,hf⟩
    subst m
    have hd : ExactDim (π.comp σ) p := ⟨hf,fun _ lt h => small ⟨_,lt,h⟩⟩
    exact h _ n σ (coreOver π hd)

end Monodromy.Singular
