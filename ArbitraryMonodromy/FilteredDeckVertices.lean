module

public import ArbitraryMonodromy.FilteredDeckSystem
public import ArbitraryMonodromy.FilteredDeckExtend
public import ArbitraryMonodromy.FilteredDeckStandard
public import ArbitraryMonodromy.BarTransport

@[expose] public section

/-! Local restriction at a vertex is surjective in each degree. For
the base it induces an isomorphism by contractibility of representables. -/

noncomputable section
namespace Monodromy.PL.Bar
open Shape
variable {S T : Shape} {p q : ℕ}

theorem restrict_quasi (f : Ord q p) : (restrict f).pull.QuasiIso := by
  let A := (standard p).forms
  let B := (standard q).forms
  let r := (restrict f).pull
  intro i
  cases i with
  | zero =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z,rfl⟩ := A.onto 0 x
      have hz : r.map 0 z.val = 0 :=
        congrArg Subtype.val (B.zero_injective (hx.trans (map_zero _).symm))
      obtain ⟨c,hc⟩ := standard_constants p z
      rw [hc,map_smul,r.map_unit] at hz
      have e : c = 0 := (smul_eq_zero.mp hz).resolve_right (standard_connected q).unit_ne
      rw [e,zero_smul] at hc
      rw [show z = 0 from Subtype.ext hc,map_zero]
    · intro y
      obtain ⟨z,rfl⟩ := B.onto 0 y
      obtain ⟨c,hc⟩ := standard_constants q z
      refine ⟨A.toH 0 ⟨c • A.unit,show A.d 0 _ = 0 by rw [map_smul,A.closed,smul_zero]⟩,?_⟩
      exact congrArg (B.toH 0) (Subtype.ext
        ((map_smul (r.map 0) c A.unit).trans ((congrArg (c • ·) r.map_unit).trans hc.symm)))
  | succ i =>
    exact ⟨fun x y _ => (standard_vanish p i).allEq x y,
      fun y => ⟨0,(standard_vanish q i).allEq _ y⟩⟩

lemma restrict_inj (f : Ord 0 p) (n : ℕ) : Function.Injective ((restrict f).app n) := by
  intro x y _
  apply OrderHom.ext
  funext i
  exact Fin.ext (by omega)

lemma sub_inj (π : T.Hom S) (a : S.obj p) (f : Ord 0 p) (n : ℕ) :
    Function.Injective ((Fibre.sub π a f).app n) := by
  intro x y h
  exact Subtype.ext (Prod.ext (restrict_inj f n (congrArg (fun z => z.val.1) h))
    (congrArg (fun z => z.val.2) h))

theorem base_vertices (S : Shape) : (baseSystem S).Vertices :=
  fun _ f => Cx.Map.good (chain (restrict f).pull)
    ((restrict f).pull_surjective (restrict_inj f)) ((chain_iff _).mpr (restrict_quasi f))

theorem lift_vertices (π : T.Hom S)
    (hq : ∀ {p q : ℕ} (a : S.obj p) (f : Ord q p), (Fibre.sub π a f).pull.QuasiIso) :
    (liftSystem π).Vertices :=
  fun a f => Cx.Map.good (chain (Fibre.sub π a f).pull)
    ((Fibre.sub π a f).pull_surjective (sub_inj π a f))
      ((chain_iff _).mpr (hq a f))

end Monodromy.PL.Bar
