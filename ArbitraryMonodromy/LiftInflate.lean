module

public import ArbitraryMonodromy.LiftClass
public import ArbitraryMonodromy.FilteredFundamental

@[expose] public section

/-! Lift an absolute cocycle to the relative quotient by the fundamental simplex cochain. -/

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
abbrev AbsCycles (π : C(Y,X)) (s : Simplex X p) (L : System k X) (q : ℕ) :=
  (D k π s).cycles q (constant Unit (L.obj (stalk s)))

def inflate (π : C(Y,X)) (s : Simplex X p) (L : System k X) (q : ℕ) :
    AbsCycles π s L q →ₗ[k] (Lift π s (p+q) → L.obj (stalk s)) :=
  (baseCup π s (L.obj (stalk s)) rfl).comp ((D k π s).cycles q _).subtype

lemma inflate_closed (x : AbsCycles π s L q) : RelClosed (inflate π s L q x) :=
  baseCup_closed rfl (x := x.val) x.property

def readZ (π : C(Y,X)) (c : Cell X p) (L : System k X) (q : ℕ) :
    relZ π L c (↑p+↑q) →ₗ[k] (Lift π c.val (p+q) → L.obj (stalk c.val)) :=
  (observe π c.val L (p+q)).comp (relZ π L c (↑p+↑q)).subtype

lemma readZ_closed (z : relZ π L c (↑p+↑q)) : RelClosed (readZ π c L q z) := by
  apply (is_closed (n := p+q) (c := c) (z := z.val) (shift_mem z.property.1 le_rfl (by omega))).mp
  rw [Int.natCast_add]
  exact z.property

lemma readZ_exact (z : relZ π L c (↑p+↑q)) :
    (relN π L c (↑p+↑q)).mkQ z = 0 ↔ RelExact (readZ π c L q z) := by
  have he := is_exact (c := c) (n := p+q) (z := z.val)
    (shift_mem z.property.1 le_rfl (by omega))
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  erw [Int.natCast_add] at he
  exact he

lemma readZ_onto (x : AbsCycles π c.val L q) :
    ∃ z, readZ π c L q z = inflate π c.val L q x := by
  have hc := inflate_closed x
  obtain ⟨z,hz,h⟩ := rel_exists (c := c) hc.1
  refine ⟨⟨z,?_⟩,h⟩
  rw [← Int.natCast_add]
  exact (is_closed hz).mpr (h.symm ▸ hc)

def inflateZ (π : C(Y,X)) (c : Cell X p) (L : System k X) (q : ℕ)
    (x : AbsCycles π c.val L q) : relZ π L c (↑p+↑q) :=
  (readZ_onto (c := c) x).choose

lemma readZ_inflate (x : AbsCycles π c.val L q) :
    readZ π c L q (inflateZ π c L q x) = inflate π c.val L q x :=
  (readZ_onto (c := c) x).choose_spec

lemma readZ_same {z w : relZ π L c (↑p+↑q)}
    (e : readZ π c L q z = readZ π c L q w) :
    (relN π L c (↑p+↑q)).mkQ z = (relN π L c (↑p+↑q)).mkQ w := by
  rw [← sub_eq_zero,← map_sub,readZ_exact,map_sub,e,sub_self]
  generalize p+q = r
  cases r with
  | zero => rfl
  | succ n => exact ⟨0,fun _ _ => rfl, map_zero _⟩

def inflateClass (π : C(Y,X)) (c : Cell X p) (L : System k X) (q : ℕ) :
    AbsCycles π c.val L q →ₗ[k] Singular.Relative π L c (↑p+↑q) where
  toFun x := (relN π L c (↑p+↑q)).mkQ (inflateZ π c L q x)
  map_add' x y := by
    rw [← map_add]
    apply readZ_same
    rw [map_add,readZ_inflate,readZ_inflate,readZ_inflate,map_add]
  map_smul' r x := by
    rw [RingHom.id_apply,← map_smul]
    apply readZ_same
    rw [map_smul,readZ_inflate,readZ_inflate,map_smul]

end Lift

end Monodromy.Singular
