module

public import ArbitraryMonodromy.SerreFiltration
public import ArbitraryMonodromy.DescendPullback
public import ArbitraryMonodromy.DescendFilteredMap

@[expose] public section

/-! A functorial cohomological spectral sequence of a continuous map.
Its filtration is defined directly on singular cochains with coefficients
pulled back from the base. This construction needs no fibration hypothesis. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable (k : Type u) [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L M N : System k X}

abbrev totalCochains := (data k Y).cochains.pullback π

def filtrationData : (totalCochains k π).Filtration where
  F p n L := filtration π p n ((pullback π).obj L)
  mono h := filt_mono π h
  differential hx := filt_d π hx
  map f _ hx := filt_map π ((pullback π).map f) hx

theorem multiplicative : (filtrationData k π).Multiplicative :=
  by
    intro L M N c p q a b t e x y hx hy
    exact filt_cup π (c.pullback π) e hx hy

theorem leibniz : (totalCochains k π).Leibniz :=
  CochainData.Leibniz.pullback (D := (data k Y).cochains) (data k Y).cochains_leibniz π

abbrev complex (L : System k X) : Filtered.{u,max u w} k :=
  (filtrationData k π).filtered L

def sequence : LocalSystems.Sequence.{u,v,max u w} k X :=
  (filtrationData k π).sequence

variable {k}
lemma mem_F {p t : ℤ} {x : (totalCochains k π).Total L} :
    x ∈ (complex k π L).F p t ↔
      ∀ i : ℕ, x i ∈ filtration π p i ((pullback π).obj L) ∧ ((i : ℤ) ≠ t → x i = 0) := Iff.rfl

lemma exhaustive {p t : ℤ} (le : p ≤ 0) :
    (complex k π L).F p t = (complex k π L).F 0 t := by
  apply le_antisymm _ ((complex k π L).mono le)
  intro x hx
  exact (mem_F π).mpr fun i => ⟨by rw [filt_full π le_rfl]; trivial, ((mem_F π).mp hx i).2⟩

lemma separated {p t : ℤ} (lt : t < p) : (complex k π L).F p t = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change (totalCochains k π).Total L at x
  apply funext
  intro i
  obtain ⟨hx,he⟩ := (mem_F π).mp hx i
  by_cases h : (i : ℤ) = t
  · rw [filt_zero π (by omega : (i : ℤ) < p)] at hx
    exact hx
  · exact he h

open CategoryTheory.Limits Filtered

theorem quadrant (L : System k X) (r a i : ℤ) (outside : a < 0 ∨ i < 0) :
    IsZero (((complex k π L).page r).X (a,i)) := by
  let A := complex k π L
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have zero (x : A.E r (a,i)) : x = 0 := by
    obtain ⟨z,rfl⟩ := Filtered.repr x
    apply (cl_zero z).mpr
    apply Submodule.mem_sup_left
    have hz : z.val ∈ (complex k π L).F a (a+i) := (memZ.mp z.property).1
    change z.val ∈ (complex k π L).F (a+1) (a+i)
    rcases outside with h|h
    · rw [exhaustive π (by omega : a+1 ≤ 0)]
      rwa [exhaustive π h.le] at hz
    · rw [separated π (by omega : a+i < a)] at hz
      rw [show z.val = 0 from hz]
      exact Submodule.zero_mem _
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end Monodromy.Singular
