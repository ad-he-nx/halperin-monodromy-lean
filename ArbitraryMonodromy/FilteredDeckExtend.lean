module

public import ArbitraryMonodromy.FilteredDeckForms

@[expose] public section

/-! Any compatible assignment on a simplicial subset extends. The
extension only uses lower dimensional faces of the additional cells. -/

noncomputable section
namespace Monodromy.PL.Shape
open Diagram
variable {A B : Shape} {k : Type} [Field k] {C : Diagram k}

theorem extend (f : A.Hom B) (hf : ∀ p, Function.Injective (f.app p))
    (hc : C.Extend) {n : ℕ} (x : C.deckForms A n) :
    ∃ y : C.deckForms B n, ∀ p s, y.val p (f.app p s) = x.val p s := by
  classical
  let T (p : ℕ) := B.obj p → C.obj p n
  let P (p : ℕ) (g : T p) := ∀ a : A.obj p, g (f.app p a) = x.val p a
  let R (p q : ℕ) (g : T p) (h : T q) := ∀ u : Face q p, ∀ b : B.obj p,
    C.res u n (g b) = h (B.face b u.toOrderHom)
  have st : Step P R := by
    intro p z hz hr
    have can (b : B.obj p) :
        ∃ y : C.obj p n, (∀ a, f.app p a = b → y = x.val p a) ∧
          ∀ q hq (u : Face q p), C.res u n y = z q hq (B.face b u.toOrderHom) := by
      by_cases h : b ∈ Set.range (f.app p)
      · obtain ⟨a,rfl⟩ := h
        refine ⟨x.val p a,fun a' e => congrArg (x.val p) ((hf p e).symm),fun q hq u => ?_⟩
        rw [← f.natural,hz q hq]
        exact x.property u a
      · obtain ⟨y,hy⟩ := hc p n (fun q hq u => z q hq (B.face b u.toOrderHom)) (by
          intro q hq u r hqu v
          rw [hr q hq r hqu,B.face_comp]
          rfl)
        exact ⟨y,fun a e => (h ⟨a,e⟩).elim,hy⟩
    choose g hg hres using can
    exact ⟨g,fun a => hg _ a rfl,fun q hq u b => hres b q hq u⟩
  let : ∀ p : ℕ, Inhabited (T p) := fun _ => ⟨fun _ => 0⟩
  let y (p : ℕ) := stage P R st p
  have hs : y ∈ C.deckForms B n := by
    intro p q u b
    rcases (face_le u).eq_or_lt with he|hl
    · subst q
      rw [face_self u]
      exact (C.res_id p n (y p b)).trans (congrArg (y p) (B.face_id b).symm)
    · exact (stage_ok P R st p).2 q hl u b
  exact ⟨⟨y,hs⟩,fun p => (stage_ok P R st p).1⟩

theorem Hom.pull_surjective (f : A.Hom B) (hf : ∀ p, Function.Injective (f.app p)) (n : ℕ) :
    Function.Surjective (f.pull.map n) := by
  intro x
  obtain ⟨y,hy⟩ := extend f hf (DGA.extend Cylinder.cone) x
  exact ⟨y,Subtype.ext (funext fun p => funext (hy p))⟩

end Monodromy.PL.Shape
