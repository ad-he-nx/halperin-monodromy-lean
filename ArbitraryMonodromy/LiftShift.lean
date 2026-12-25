module

public import ArbitraryMonodromy.LiftInflate

@[expose] public section

/-! From the relative degree shift to a linear comparison, characterized on representatives. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData

open Filtered
variable {c : Cell X p} {q : ℕ}
structure Shift (k : Type u) [Field k] (π : C(Y,X)) : Prop where
  onto : ∀ {p q : ℕ} (c : Cell X p) (L : System k X) (z : relZ π L c (↑p+↑q)),
    ∃ x : AbsCycles π c.val L q, RelExact (readZ π c L q z - inflate π c.val L q x)
  ker : ∀ {p q : ℕ} (s : Simplex X p) (L : System k X) (x : AbsCycles π s L q),
    RelExact (inflate π s L q x) ↔ (D k π s).toH q _ x = 0

namespace Shift
variable (h : Shift k π) (c : Cell X p) (L : System k X) (q : ℕ)
include h in
lemma kernel (x : AbsCycles π c.val L q) :
    inflateClass π c L q x = 0 ↔ (D k π c.val).toH q _ x = 0 := by
  change (relN π L c (↑p+↑q)).mkQ (inflateZ π c L q x) = 0 ↔ _
  rw [readZ_exact,readZ_inflate]
  exact h.ker c.val L x

def descend : H π c.val (L.obj (stalk c.val)) q →ₗ[k] Singular.Relative π L c (↑p+↑q) :=
  ((D k π c.val).boundaries q (constant Unit (L.obj (stalk c.val)))).liftQ
    (inflateClass π c L q) (by
      intro x hx
      exact (h.kernel c L q x).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx))

lemma descend_toH (x : AbsCycles π c.val L q) :
    h.descend c L q ((D k π c.val).toH q _ x) = inflateClass π c L q x := rfl

lemma descend_eq (x : AbsCycles π c.val L q) (z : relZ π L c (↑p+↑q)) :
    (relN π L c (↑p+↑q)).mkQ z = h.descend c L q ((D k π c.val).toH q _ x) ↔
      RelExact (readZ π c L q z - inflate π c.val L q x) := by
  change _ = (relN π L c (↑p+↑q)).mkQ (inflateZ π c L q x) ↔ _
  rw [← sub_eq_zero,← map_sub,readZ_exact,map_sub,readZ_inflate]

theorem bijective : Function.Bijective (h.descend c L q) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (D k π c.val).onto q _ x
    exact (h.kernel c L q z).mp hx
  · intro y
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x,hx⟩ := h.onto c L z
    exact ⟨_,((h.descend_eq c L q x z).mpr hx).symm⟩

def equiv : Singular.Relative π L c (↑p+↑q) ≃ₗ[k] H π c.val (L.obj (stalk c.val)) q :=
  (LinearEquiv.ofBijective _ (h.bijective c L q)).symm

lemma equiv_spec (z : relZ π L c (↑p+↑q)) (x : AbsCycles π c.val L q) :
    h.equiv c L q ((relN π L c (↑p+↑q)).mkQ z) = (D k π c.val).toH q _ x ↔
      RelExact (readZ π c L q z - inflate π c.val L q x) :=
  (LinearEquiv.symm_apply_eq _).trans (h.descend_eq c L q x z)

end Shift

end Lift

end Monodromy.Singular
