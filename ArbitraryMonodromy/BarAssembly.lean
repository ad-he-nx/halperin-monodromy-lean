module

public import ArbitraryMonodromy.BarSystem

/-! Simultaneous assembly on all simplices, including degeneracies.
When a simplex is degenerate, its value is forced by one of minimal
dimension. This prescription agrees with every other factorization. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

namespace System

variable (D : System S) {a : S.obj p} {b : S.obj q} {c : S.obj r}

lemma forced {u : D.Lower n p} (hu : D.Full u)
    (hq : q < p) (h : MinDim a q) {f : Ord p q} (e : S.face b f = a)
    (hr : r < p) (t : S.obj r) (g : Ord p r) (l : S.face t g = a) :
    D.pull l (u r hr t) = D.pull e (u q hq b) := by
  induction r with
  | zero =>
    have hq' : q = 0 := by
      by_contra hn
      exact h 0 (by omega) t g l
    subst q
    have hg : f = g := h.unique e l
    subst g
    obtain ⟨k,hk,_⟩ := Singular.ordinalSection (h.surj e) 0
    have et : b=t := by
      have hh := congrArg (fun z => S.face z k) (e.trans l.symm)
      simp only [S.face_comp,hk,S.face_id] at hh
      exact hh
    subst t
    rfl
  | succ r ih =>
    by_cases sg : Function.Surjective g
    · obtain ⟨k,hk,_⟩ := Singular.ordinalSection sg 0
      have et : S.face b (f.comp k) = t := by
        rw [← S.face_comp,e,← l,S.face_comp,hk,S.face_id]
      rw [← hu q hq (r+1) hr b t _ et]
      exact D.twice et l e (h.unique (compose et l) e) _
    · unfold Function.Surjective at sg
      push Not at sg
      obtain ⟨i,hi⟩ := sg
      obtain ⟨w,hw⟩ := Singular.missVertex g i hi
      let g' := omitAt r i
      have e₁ : S.face t g' = S.face t g' := rfl
      have e₂ : S.face (S.face t g') w = a := by
        rw [S.face_comp,show g'.comp w = g from hw,l]
      rw [← ih (by omega) _ w e₂,← hu _ hr r (by omega) _ _ _ e₁]
      exact (D.twice e₁ e₂ l hw _).symm

lemma diagonal (z : D.Layer n p) (u : D.Lower n p)
    (h : ∀ q hq, D.Compat z (u q hq) ∧ D.Compat (u q hq) z) :
    D.Compat z z := by
  intro a b f e
  by_cases sf : Function.Surjective f
  · have eq := Singular.ordinalRigid f sf
    subst f
    have eb : a = b := (S.face_id a).symm.trans e
    cases eb
    exact D.self a n _
  cases p with
  | zero => exact (sf (fun i => ⟨0,by omega⟩)).elim
  | succ p =>
    unfold Function.Surjective at sf
    push Not at sf
    obtain ⟨i,hi⟩ := sf
    obtain ⟨w,hw⟩ := Singular.missVertex f i hi
    have e₁ : S.face a (omitAt p i) = S.face a (omitAt p i) := rfl
    have e₂ : S.face (S.face a (omitAt p i)) w = b := by rw [S.face_comp,hw,e]
    rw [← D.twice e₁ e₂ e hw,(h p (by omega)).1 _ _ _ e₁,(h p (by omega)).2 _ _ _ e₂]

variable (P : ∀ p (s : S.obj p), D.V s n → Prop)
    (stable : ∀ p q, p < q → ∀ (s : S.obj p) (t : S.obj q) (f : Ord q p)
      (e : S.face s f = t) x, P p s x → P q t (D.pull e x))
    (fill : ∀ p (s : S.obj p) (v : D.Boundary s n), D.Matches v →
      (∀ q h f, P q (S.face s f) (v q h f)) → ∃ x, P p s x ∧ D.Restricts x v)

include stable fill in
theorem assemble : ∃ v : D.Values n, D.Coherent v ∧ ∀ p s, P p s (v p s) := by
  let L (p : ℕ) (u : D.Layer n p) := D.Compat u u ∧ ∀ a, P p a (u a)
  let R (p q : ℕ) (u : D.Layer n p) (v : D.Layer n q) := D.Compat u v ∧ D.Compat v u
  have st : Step L R := by
    intro p u h k
    have hu : D.Full u := by
      intro q hq r hr
      rcases lt_trichotomy q r with h'|rfl|h'
      · exact (k r hr q h').2
      · exact (h q hq).1
      · exact (k q hq r h').1
    have aux (a : S.obj p) : ∃ x, P p a x ∧ D.Restricts x (D.atFaces u a) ∧
        ∀ q hq (b : S.obj q) (f : Ord p q) (e : S.face b f = a), D.pull e (u q hq b) = x := by
      obtain ⟨q,hq,m,b,f,e⟩ := minimize a
      rcases hq.eq_or_lt with rfl|hl
      · obtain ⟨x,hx,he⟩ := fill _ a _ (D.match_faces hu a)
          (fun r hr _ => (h r hr).2 _)
        exact ⟨x,hx,he,fun r hr t g l => (m r hr t g l).elim⟩
      · refine ⟨_,stable _ _ hl b a f e _ ((h _ hl).2 b),?_,fun _ => D.forced hu hl m e⟩
        intro r hr g
        rw [D.twice e rfl (compose e (show S.face a g = S.face a g from rfl)) rfl]
        exact hu q hl r hr b (S.face a g) _ _
    choose v hv he ht using aux
    have hh (q) (hq : q<p) : R p q v (u q hq) := by
      constructor
      · rintro a _ g rfl
        exact he a q hq g
      · exact fun b a g e => ht a q hq b g e
    exact ⟨v,⟨D.diagonal v u hh,hv⟩,hh⟩
  let : ∀ p, Inhabited (D.Layer n p) := fun _ => ⟨fun _ => 0⟩
  refine ⟨stage L R st,?_,fun p => (stage_ok L R st p).1.2⟩
  intro p q
  rcases lt_trichotomy p q with h|rfl|h
  · exact ((stage_ok L R st q).2 p h).2
  · exact (stage_ok L R st p).1.1
  · exact ((stage_ok L R st p).2 q h).1

end System
end Monodromy.PL.Bar
