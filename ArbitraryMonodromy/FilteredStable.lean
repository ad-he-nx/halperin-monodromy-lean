module

public import ArbitraryMonodromy.FilteredLimit

@[expose] public section

/-! Identification of eventual filtered cycles and the induced
filtration on the cohomology group. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable {A : Filtered.{u,v} k} {r n p : ℤ} {i : Index}
    {T : ModuleCat.{v} k}

lemma Bounded.le_zero (h : A.Bounded) (p n) : A.F p n ≤ A.F 0 n := by
  rcases le_total p 0 with hp|hp
  · rw [h.full hp]
  · exact A.mono hp

lemma Bounded.first_quadrant (h : A.Bounded) (r : ℤ) (i : Index)
    (out : i.1 < 0 ∨ i.2 < 0) : IsZero ((A.page r).X i) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have vanish (x : A.E r i) : x = 0 := by
    obtain ⟨z,rfl⟩ := repr x
    apply (cl_zero z).mpr
    apply Submodule.mem_sup_left
    have hz := (memZ.mp z.property).1
    rcases out with left|right
    · rw [h.full (show i.1 + 1 ≤ 0 by omega)]
      exact h.le_zero _ _ hz
    · rw [h.zero (show total i < i.1 by unfold total; omega),Submodule.mem_bot] at hz
      rw [hz]; exact Submodule.zero_mem _
  exact ⟨fun x y => (vanish x).trans (vanish y).symm⟩

def Stable (r : ℤ) (i : Index) : Prop := i.1+1 ≤ r ∧ i.2+1 < r

lemma Bounded.stable_cycles (h : A.Bounded) (s : Stable r i) (x : A.C) :
    x ∈ A.Z r i ↔ x ∈ A.F i.1 (total i) ∧ A.d x = 0 := by
  rw [memZ,h.zero (show total i+1 < i.1+r by unfold total; unfold Stable at s; omega),
    Submodule.mem_bot]

lemma Bounded.stable_boundaries (h : A.Bounded) (s : Stable r i) (x : A.C) :
    x ∈ A.B r i ↔ ∃ z ∈ A.F 0 (total i-1), x - A.d z ∈ A.F (i.1+1) (total i) := by
  rw [memB,h.full (show i.1+1-r ≤ 0 by unfold Stable at s; omega)]

namespace Abutment
variable (W : A.Abutment n T)

/-- Image of closed cochains in filtration at least p. -/
def level (p : ℤ) : Submodule k T :=
  ((A.F p n).comap (A.cycles n).subtype).map W.proj

lemma mem_level {x : T} : x ∈ W.level p ↔
    ∃ z : A.cycles n, z.val ∈ A.F p n ∧ W.proj z = x := Submodule.mem_map

lemma antitone : Antitone W.level := by
  intro p q hp x hx
  obtain ⟨z,hz,rfl⟩ := W.mem_level.mp hx
  exact W.mem_level.mpr ⟨z,A.mono hp hz,rfl⟩

lemma exhaustive : W.level 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z,rfl⟩ := W.surj x
  exact W.mem_level.mpr ⟨z,z.property.1,rfl⟩

lemma bounded (h : A.Bounded) (hp : n < p) : W.level p = ⊥ := by
  rw [level,h.zero hp]
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Submodule.mem_map.mp hx
  have eq : z = 0 := Subtype.ext hz
  rw [eq,map_zero]

/-- The p-th graded piece of the induced filtration on Hⁿ. -/
abbrev Gr (p : ℤ) := (W.level p) ⧸ (W.level (p+1)).comap (W.level p).subtype

def quotient (p : ℤ) : W.level p →ₗ[k] W.Gr p :=
  ((W.level (p+1)).comap (W.level p).subtype).mkQ

lemma quotient_zero (x : W.level p) : W.quotient p x = 0 ↔ x.val ∈ W.level (p+1) :=
  Submodule.Quotient.mk_eq_zero _

end Abutment
end Monodromy.Filtered
