module

public import ArbitraryMonodromy.RelativeCell
public import ArbitraryMonodromy.FirstRow

@[expose] public section

/-! Normalized base cochains are exactly arbitrary values on nondegenerate simplices. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}
variable {p : ℕ}

lemma normalized_iff (x : Cochains L p) :
    Normalized x ↔ ∀ σ : Simplex X p, ¬ExactDim σ p → x σ = 0 := by
  constructor
  · intro hx σ hs
    have H : ∃ m < p, Factors σ m := by
      by_contra! h
      exact hs ⟨Factors.self _,h⟩
    obtain ⟨m,hm,τ,f,rfl⟩ := H
    have h : restrict L (onDelta f) x = 0 := hx m hm f
    rw [← evaluate_first (τ.comp (onDelta f)) x,← evaluate_restrict,h,map_zero]
  · intro h m hm f
    funext σ
    change (L.map (edge σ (onDelta f (first p)) (first m))).hom (x (σ.comp (onDelta f))) = 0
    rw [h _ (fun h => h.2 m hm ⟨σ,f,rfl⟩),map_zero]

abbrev AtCells (L : System k X) (p : ℕ) :=
  ∀ s : Cell X p, L.obj ⟨s.val (first p)⟩

def insertCells (L : System k X) (p : ℕ) :
    AtCells L p →ₗ[k] Cochains L p := by
  classical
  exact {
    toFun := fun x σ => if h : ExactDim σ p then x ⟨σ,h⟩ else 0
    map_add' := by
      intro x y
      funext σ
      simp only [Pi.add_apply]
      split <;> simp
    map_smul' := by
      intro c x
      funext σ
      simp only [RingHom.id_apply,Pi.smul_apply]
      split <;> simp }

lemma insert_at (x : AtCells L p) (s : Cell X p) : insertCells L p x s.val = x s :=
  dite_eq_left s.property

theorem insert_injective : Function.Injective (insertCells L p) := by
  intro x y h
  funext s
  rw [← insert_at x s,h,insert_at]

theorem insert_image (x : Cochains L p) :
    (∃ z, insertCells L p z = x) ↔ Normalized x := by
  rw [normalized_iff]
  constructor
  · rintro ⟨z,rfl⟩ σ h
    exact dite_eq_right h
  · intro h
    refine ⟨fun s => x s.val,?_⟩
    funext σ
    by_cases H : ExactDim σ p
    · exact insert_at (fun s : Cell X p => x s.val) ⟨σ,H⟩
    · exact (dite_eq_right H).trans (h σ H).symm

lemma normalized_ext {x y : Cochains L p} (hx : Normalized x) (hy : Normalized y)
    (h : ∀ s : Cell X p, x s.val = y s.val) : x = y := by
  funext σ
  by_cases H : ExactDim σ p
  · exact h ⟨σ,H⟩
  rw [(normalized_iff _).mp hx σ H,(normalized_iff _).mp hy σ H]

end Monodromy.Singular
