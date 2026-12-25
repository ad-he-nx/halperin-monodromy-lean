module

public import ArbitraryMonodromy.LiftRelative
public import ArbitraryMonodromy.DescendFilteredProduct

@[expose] public section

/-! Compare cycles and boundaries on a single projected simplex with relative lifts. -/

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
variable {c : Cell X p} {z : (complex k π L).C} {r : ℤ}

def observe (π : C(Y,X)) (s : Simplex X p) (L : System k X) (n : ℕ) :
    (complex k π L).C →ₗ[k] (Lift π s n → L.obj (stalk s)) :=
  (view π s L n).comp (LinearMap.proj n : (totalCochains k π).Total L →ₗ[k] _)

lemma observe_diff (z : (complex k π L).C) :
    observe π s L (n+1) ((complex k π L).d z) =
      d π s (L.obj (stalk s)) n (observe π s L n z) :=
  view_d (s := s) (π := π) (L := L) (n := n) (z n)

lemma vanish_view (hz : z ∈ (complex k π L).F r n) :
    z ∈ vanishing π c L ↔ observe π c.val L n z = 0 := by
  constructor
  · intro h
    funext a
    exact (congrArg (atLift L a) (h n a.σ ⟨a.θ,a.eqn⟩)).trans (map_zero _)
  · rintro h i σ ⟨f,e⟩
    by_cases hi : i = n
    · subst i
      let a : Lift π c.val n := ⟨f,σ,e⟩
      exact (map_eq_zero_iff _ (atLift L a).injective).mp (congrFun h a)
    · erw [((mem_F π).mp hz i).2 (by omega)]
      rfl

lemma is_closed (hz : z ∈ (complex k π L).F p n) :
    z ∈ relZ π L c n ↔ RelClosed (observe π c.val L n z) := by
  have H := (complex k π L).differential hz
  have eq := vanish_view (c := c) (n := n+1) (shift_mem H le_rfl (by omega))
  rw [observe_diff] at eq
  have hr : Relative (observe π c.val L n z) := view_relative c.property (((mem_F π).mp hz n).1)
  exact (and_iff_right hz).trans (eq.trans (and_iff_right hr).symm)

lemma rel_exists {y : Lift π c.val n → L.obj (stalk c.val)} (hy : Relative y) :
    ∃ z ∈ (complex k π L).F p n, observe π c.val L n z = y := by
  obtain ⟨x,hx,rfl⟩ := view_onto c.property hy
  refine ⟨(totalCochains k π).pack L n x,
    (filtrationData k π).pack_mem (L := L) (p := p) (i := n) rfl hx,?_⟩
  exact congrArg (view π c.val L n) ((totalCochains k π).pack_same n x)

lemma is_exact (hz : z ∈ (complex k π L).F p n) :
    z ∈ relB π L c n ↔ RelExact (observe π c.val L n z) := by
  rw [Singular.relB_iff]
  cases n with
  | zero =>
    rw [RelExact,← vanish_view hz]
    constructor
    · rintro ⟨y,hy,h⟩
      rw [separated π (by omega : (↑(0:ℕ) : ℤ) - 1 < p)] at hy
      rw [show y = 0 from hy,map_zero,sub_zero] at h
      exact h
    · exact fun h => ⟨0,Submodule.zero_mem _,by rw [map_zero,sub_zero]; exact h⟩
  | succ n =>
    have he : (↑(n+1) : ℤ) - 1 = n := by omega
    rw [he,RelExact]
    have sub {y} (h : y ∈ (complex k π L).F p n) :
        z - (complex k π L).d y ∈ (complex k π L).F p (n+1 : ℕ) :=
      Submodule.sub_mem _ hz (shift_mem ((complex k π L).differential h) le_rfl (by omega))
    constructor
    · rintro ⟨y,hy,h⟩
      have hh := (vanish_view (sub hy)).mp h
      rw [map_sub,observe_diff,sub_eq_zero] at hh
      exact ⟨observe π c.val L n y,view_relative c.property (((mem_F π).mp hy n).1),hh.symm⟩
    · rintro ⟨x,hx,e⟩
      obtain ⟨y,hy,rfl⟩ := rel_exists hx
      refine ⟨y,hy,(vanish_view (sub hy)).mpr ?_⟩
      rw [map_sub,observe_diff,e,sub_self]

end Lift

end Monodromy.Singular
