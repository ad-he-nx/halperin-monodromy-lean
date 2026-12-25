module

public import ArbitraryMonodromy.RelativeCell

@[expose] public section

/-! Relative cohomology over a single simplex and gluing over the whole base. -/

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

/-- Local cochains agreeing on the boundary (here all zero) glue. -/
lemma glue (a : Cell X p → (A).C)
    (ha : ∀ s, a s ∈ (A).F p t) :
    ∃ x ∈ (A).F p t, ∀ s, x - a s ∈ vanishing π s L := by
  classical
  let x : (totalCochains k π).Total L := fun n (σ : Simplex Y n) =>
    if h : ExactDim (π.comp σ) p then
      (show Cochains ((pullback π).obj L) n from a (coreOf π h) n) σ else 0
  refine ⟨x,(mem_F π).mpr fun n => ⟨?_,?_⟩,?_⟩
  · intro σ m lt h
    exact dite_eq_right (fun e : ExactDim (π.comp σ) p => e.2 m (by omega) h)
  · intro ne
    funext σ
    change (if h : ExactDim (π.comp σ) p then
      (show Cochains ((pullback π).obj L) n from a (coreOf π h) n) σ else 0) = 0
    split
    · next h =>
      erw [((mem_F π).mp (ha (coreOf π h)) n).2 ne]
      rfl
    · rfl
  · intro s n σ hs
    change (if h : ExactDim (π.comp σ) p then
      (show Cochains ((pullback π).obj L) n from a (coreOf π h) n) σ else 0) -
        (show Cochains ((pullback π).obj L) n from a s n) σ = 0
    apply sub_eq_zero.mpr
    split
    · next h => rw [core_eq π h hs]
    · next h =>
      have lt : ∃ m < p, Factors (π.comp σ) m := by
        by_contra! h'
        obtain ⟨θ,e⟩ := hs
        exact h ⟨⟨s.val,θ,e⟩,h'⟩
      obtain ⟨m,hm,hf⟩ := lt
      exact (((mem_F π).mp (ha s) n).1 σ m (by omega) hf).symm

/-- Relative cocycles over the abstract simplex s, extended arbitrarily
outside it. Fᵖ imposes zero on all lifted faces of smaller dimension. -/
def relZ (L : System k X) (s : Cell X p) (t : ℤ) : Submodule k (complex k π L).C :=
  (complex k π L).F p t ⊓ (vanishing π s L).comap (complex k π L).d

/-- Mod out by arbitrary changes outside s and relative boundaries. -/
def relB (L : System k X) (s : Cell X p) (t : ℤ) : Submodule k (complex k π L).C :=
  vanishing π s L ⊔ ((complex k π L).F p (t-1)).map (complex k π L).d

abbrev relN (L : System k X) (s : Cell X p) (t : ℤ) :=
  (relB π L s t).comap (relZ π L s t).subtype

abbrev Relative (L : System k X) (s : Cell X p) (t : ℤ) :=
  (relZ π L s t) ⧸ relN π L s t

variable {π} {s : Cell X p}

lemma relB_iff : x ∈ relB π L s t ↔
    ∃ y ∈ (A).F p (t-1), x - (A).d y ∈ vanishing π s L := by
  constructor
  · intro h
    obtain ⟨w,hw,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨y,hy,by simpa using hw⟩
  · rintro ⟨y,hy,h⟩
    exact Submodule.mem_sup.mpr ⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩

lemma all_relZ {i : ℤ} (hx : x ∈ (A).F p (p+i)) :
    x ∈ (A).Z 1 (p,i) ↔ ∀ s : Cell X p, (A).d x ∈ vanishing π s L :=
  (and_iff_right hx).trans (vanish_iff ((A).differential hx))

lemma all_relB {i : ℤ} (hx : x ∈ (A).F p (p+i)) :
    x ∈ (A).B 1 (p,i) ↔ ∀ s : Cell X p, x ∈ relB π L s (p+i) := by
  rw [memB]
  change (∃ z ∈ (A).F ((p:ℤ)+1-1) (p+i-1), x - (A).d z ∈ (A).F ((p:ℤ)+1) (p+i)) ↔ _
  rw [add_sub_cancel_right]
  have sub {y} (h : y ∈ (A).F p (p+i-1)) : x - (A).d y ∈ (A).F p (p+i) :=
    Submodule.sub_mem _ hx (shift_mem ((A).differential h) le_rfl (sub_add_cancel _ _))
  constructor
  · rintro ⟨z,hz,h⟩ s
    exact relB_iff.mpr ⟨z,hz,(vanish_iff (sub hz)).mp h s⟩
  · intro h
    choose y hy he using fun s => relB_iff.mp (h s)
    obtain ⟨z,hz,eq⟩ := glue π y hy
    refine ⟨z,hz,(vanish_iff (sub hz)).mpr fun s => ?_⟩
    have d := vanish_d (eq s)
    rw [map_sub] at d
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ (he s) d

end Monodromy.Singular
