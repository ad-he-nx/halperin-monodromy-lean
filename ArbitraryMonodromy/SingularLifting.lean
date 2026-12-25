module

public import ArbitraryMonodromy.SingularContract

@[expose] public section

/-! The homotopy lifting property implies the required cohomological
condition. Over a stationary contraction, lift simultaneously from all
points of the pullback. This yields a homotopy inverse to inclusion of
the chosen fibre, without assuming any uniqueness of lifts. -/

noncomputable section
namespace Monodromy.Singular.Fib
open scoped unitInterval
universe u v w
variable {k : Type u} [Field k] {E : Type w} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {T : Type} [TopologicalSpace T]

/-- Homotopy lifting for all parameter spaces in the universe of the total space. -/
def Hurewicz (π : C(E,X)) : Prop :=
  ∀ (Y : Type w) [TopologicalSpace Y] (f : C(Y,E)) (G : C(I × Y,X)),
    (∀ y, π (f y) = G (0,y)) →
    ∃ F : C(I × Y,E), (∀ y, F (0,y) = f y) ∧ ∀ s y, π (F (s,y)) = G (s,y)

namespace Hurewicz
variable {π : C(E,X)} (hl : Hurewicz π)

include hl in
theorem equiv (g : C(T,X)) (t : T) (c : Contraction t) :
    ∃ e : ContinuousMap.HomotopyEquiv (fibre π (g t)) (Over π g),
      e.toFun = incl π g t rfl := by
  let f : C(Over π g,E) := ⟨fun y => y.val.2, by fun_prop⟩
  let G : C(I × Over π g,X) := ⟨fun p => g (c.run (p.1,p.2.val.1)),by fun_prop⟩
  obtain ⟨F,start,covers⟩ := hl _ f G (fun y => by
    change π y.val.2 = g (c.run (0,y.val.1))
    rw [c.start]
    exact y.property)
  let i := incl π g t rfl
  let r : C(Over π g,fibre π (g t)) := {
    toFun y := ⟨F (1,y), by
      rw [covers]
      exact congrArg g (c.stop y.val.1)⟩
  }
  have left : (ContinuousMap.id _).Homotopic (r.comp i) := by
    exact ⟨{
      toFun p := ⟨F (p.1,i p.2), by
        rw [covers]
        exact congrArg g (c.fixed p.1)⟩
      map_zero_left x := Subtype.ext (start (i x))
      map_one_left _ := rfl
    }⟩
  have right : (ContinuousMap.id _).Homotopic (i.comp r) := by
    exact ⟨{
      toFun p := ⟨(c.run (p.1,p.2.val.1),F p),covers _ _⟩
      map_zero_left x := Subtype.ext (Prod.ext (c.start x.val.1) (start x))
      map_one_left x := Subtype.ext (Prod.ext (c.stop x.val.1) rfl)
    }⟩
  exact ⟨⟨i,r,left.symm,right.symm⟩,rfl⟩

include hl in
theorem bijective (k : Type u) [Field k] (g : C(T,X)) (t : T) (c : Contraction t) (n : ℕ) :
    Function.Bijective (mapH k (incl π g t rfl) n) := by
  obtain ⟨e,he⟩ := hl.equiv g t c
  rw [← he]
  exact (homotopyEquiv (ModuleCat.of k k) e n).bijective

include hl in
theorem condition (k : Type u) [Field k] : Condition k π where
  line g t := hl.bijective k g t (Contraction.interval t)
  square g t n := (hl.bijective k g t (Contraction.square t) n).2

include hl in
theorem simplex (k : Type u) [Field k] {m : ℕ} (s : Simplex X m) (t : Delta m) (n : ℕ) :
    Function.Bijective (mapH k (incl π s t rfl) n) :=
  hl.bijective k s t (Contraction.simplex t) n

end Hurewicz
end Monodromy.Singular.Fib
