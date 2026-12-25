module

public import ArbitraryMonodromy.DescendLoopOps
public import ArbitraryMonodromy.DescendOrbitRelative

@[expose] public section

/-! Singular cocycles are independent on the fibres of a function
constant along paths. We do not assume that those fibres are open. -/

noncomputable section
namespace Monodromy.Singular.Pieces
open Scalar Orbit LocalSystems.SimplexData
variable {X J k : Type} [TopologicalSpace X] [Field k]
    (d₀ : X → J) (hd : ∀ x y, Joined x y → d₀ x = d₀ y) {n : ℕ}

abbrev part (j : J) : Set X := {x | d₀ x = j}

include hd

lemma single (s : Simplex X n) :
    Set.range s ⊆ part d₀ (d₀ (s (first n))) := by
  have := contractible n
  rintro _ ⟨p,rfl⟩
  exact hd _ _ ((PathConnectedSpace.joined p (first n)).map s.continuous)

lemma assemble (z : ∀ j, co k (part d₀ j) n) :
    ∃ x : co k X n, ∀ j, res (inc (part d₀ j)) x = z j := by
  let x : co k X n := fun s => z _ (narrow s (single d₀ hd s))
  refine ⟨x,?_⟩
  intro j
  funext s
  let t := (inc (part d₀ j)).comp s
  have e : d₀ (t (first n)) = j := (s (first n)).property
  have he (i : J) (h : Set.range t ⊆ part d₀ i) (hi : i = j) :
      z i (narrow t h) = z j s := by
    subst i
    rfl
  exact he _ (single d₀ hd t) e

lemma all_zero {x : co k X n} (hx : ∀ j, res (inc (part d₀ j)) x = 0) : x = 0 :=
  funext fun s => (Orbit.vanish_iff.mpr (hx _)) s (single d₀ hd s)

lemma separate (x : H k X n) (hx : ∀ j, mapH k (inc (part d₀ j)) n x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := (D k X).onto n (L k X) x
  cases n with
  | zero =>
    have e : z = 0 := by
      apply Subtype.ext
      apply all_zero d₀ hd
      intro j
      have hh : Scalar.pull (inc (part d₀ j)) z = 0 :=
        (D k _).zero_injective _ ((hx j).trans (map_zero _).symm)
      exact congrArg Subtype.val hh
    rw [e,map_zero]
  | succ n =>
    choose v hv using fun j => (Scalar.zero_iff (Scalar.pull (inc (part d₀ j)) z)).mp (hx j)
    obtain ⟨w,hw⟩ := assemble d₀ hd v
    refine (Scalar.zero_iff z).mpr ⟨w,?_⟩
    let a : co k X (n+1) := z.val
    suffices d w - a = 0 from sub_eq_zero.mp this
    apply all_zero d₀ hd
    intro j
    rw [map_sub,←Scalar.d_res,hw,sub_eq_zero]
    exact hv j

lemma prescribe (z : ∀ j, H k (part d₀ j) n) :
    ∃ x : H k X n, ∀ j, mapH k (inc (part d₀ j)) n x = z j := by
  choose v hv using fun j => (D k _).onto n (L k _) (z j)
  obtain ⟨w,hw⟩ := assemble d₀ hd (fun j => (v j).val)
  have hc : d w = 0 := by
    apply all_zero d₀ hd
    intro j
    rw [←Scalar.d_res,hw]
    exact (v j).property
  let c : Z k X n := ⟨w,hc⟩
  refine ⟨cls c,fun j => ?_⟩
  rw [pull_cls,←hv j]
  exact congrArg cls (Subtype.ext (hw j))

end Monodromy.Singular.Pieces
