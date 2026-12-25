module

public import ArbitraryMonodromy.SingularDGAAssembly

@[expose] public section

/-! Complete the construction by adjoining identity restrictions. The
resulting semisimplicial diagram supports the comparison theorem and
has a unital associative graded-commutative product at every simplex. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {p q r n i j : ℕ}

lemma face_le (f : Face q p) : q ≤ p := by
  have h := Fintype.card_le_of_injective f f.injective
  simp at h
  exact h

lemma face_self (f : Face p p) : f = RelEmbedding.refl (· ≤ ·) :=
  RelEmbedding.ext (fun i => congrFun f.strictMono.eq_id i)

variable (cone : ∀ B : DGA k, B.Cone)

def restrict (f : Face q p) : (stage cone p).Hom (stage cone q) :=
  if h : q < p then proper cone h f
  else (Hom.id (stage cone p)).cast (congrArg (stage cone) ((face_le f).antisymm
    (not_lt.mp h)).symm)

lemma restrict_proper (h : q < p) (f : Face q p) : restrict cone f = proper cone h f :=
  dite_eq_left h

lemma restrict_self (f : Face p p) : restrict cone f = Hom.id (stage cone p) := by
  rw [restrict,dite_eq_right (lt_irrefl _)]
  rfl

lemma restrict_comp (f : Face q p) (g : Face r q)
    (n : ℕ) (x : (stage cone p).obj n) :
    (restrict cone g).map n ((restrict cone f).map n x) =
      (restrict cone (g.trans f)).map n x := by
  rcases (face_le f).eq_or_lt with h|h
  · subst q
    rw [restrict_self,face_self f]
    rfl
  rcases (face_le g).eq_or_lt with h'|h'
  · subst r
    rw [restrict_self,face_self g]
    rfl
  rw [restrict_proper cone h f,restrict_proper cone h' g,
    restrict_proper cone (lt_trans h' h)]
  exact proper_comp _ _ _ _ _ _ _

def diagram : Diagram k where
  obj p := (stage cone p).obj
  d p := (stage cone p).d
  dd p := (stage cone p).dd
  unit p := (stage cone p).unit
  closed p := (stage cone p).closed
  res f := (restrict cone f).map
  res_id p n x := by rw [restrict_self]; rfl
  res_comp f g := restrict_comp cone f g
  res_d f := (restrict cone f).map_d
  res_unit f := (restrict cone f).map_unit

def contract (p : ℕ) : (diagram cone).Contract p where
  aug := (layers cone p).contract.aug
  h := (layers cone p).contract.h
  aug_unit := (layers cone p).contract.aug_unit
  zero := (layers cone p).contract.zero
  succ := (layers cone p).contract.succ

theorem extend : (diagram cone).Extend := by
  intro p n b hb
  obtain ⟨x,hx⟩ := proper_extend cone p n b (by
    intro q hq f r hr g
    rw [← restrict_proper cone hr]
    exact hb q hq f r hr g)
  refine ⟨x,?_⟩
  intro q h f
  change (restrict cone f).map n x = _
  rw [restrict_proper cone h]
  exact hx q h f

def product : (diagram cone).Product where
  mul p := (stage cone p).mul
  unit p := (stage cone p).mul_one _ _
  natural f := (restrict cone f).map_mul
  leibniz p := (stage cone p).leibniz

end Monodromy.PL.DGA
