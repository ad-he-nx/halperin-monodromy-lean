module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import ArbitraryMonodromy.SingularOcticParallel

@[expose] public section

/-! The four-dimensional orbit space is simply connected. Paths in
the branch neighbourhood are unique up to homotopy between their ends.
Together with equivariant component lifting, this extends parallelism
to the second member of the cover. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus TwoOpen CategoryTheory
open scoped unitInterval

lemma neighbourhood {a b : V} (l r : Path a b) : arr l = arr r := by
  let f := includeB.comp reduceDown
  have he (v : Path a b) : arr v ≫ arr (retractB.evalAt b) =
      arr (retractB.evalAt a) ≫ arr (v.map f.continuous) :=
    Quotient.sound (Path.Homotopic.map_trans_evalAt retractB v)
  have hc (v : Path a b) (t : I) : reduceDown (v t) = reduceDown a :=
    ((reduceDown.continuous.comp v.continuous).isConst_of_preconnectedSpace t 0).trans
      (congrArg reduceDown v.source)
  have eq : l.map f.continuous = r.map f.continuous :=
    Path.ext (funext fun t => congrArg includeB ((hc l t).trans (hc r t).symm))
  apply (cancel_mono (arr (retractB.evalAt b))).mp
  exact (he l).trans ((congrArg (fun p => arr (retractB.evalAt a) ≫ arr p) eq).trans (he r).symm)

lemma along_V {x y : Above} (r : Path (p x) (p y)) :
    routes (p x).val ≫ arr (r.map continuous_subtypeVal) = routes (p y).val := by
  obtain ⟨g,hg,⟨l⟩⟩ := path x y ⟨r⟩
  let z : Above := ⟨g • y.val,hg⟩
  have he : p y = p z := Subtype.ext (q_smul g y.val).symm
  let r' := (l.map p.continuous).cast rfl he
  have h : r.Homotopic r' := Path.Homotopic.Quotient.eq.mp (neighbourhood r r')
  let u : C(V,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  have h' : arr (r.map continuous_subtypeVal) = arr (r'.map continuous_subtypeVal) :=
    Quotient.sound (h.map u)
  rw [h']
  exact via_lift _ (l.map continuous_subtypeVal) (fun _ => rfl)

lemma branch : On routes V := by
  intro a b r h
  have ha : a ∈ V := r.source ▸ h 0
  have hb : b ∈ V := r.target ▸ h 1
  let l : Path (⟨a,ha⟩ : V) ⟨b,hb⟩ :=
    ⟨⟨fun t => ⟨r t,h t⟩,r.continuous.subtype_mk _⟩,
      Subtype.ext r.source,Subtype.ext r.target⟩
  suffices ∀ {i j : V} (s : Path i j),
      routes i.val ≫ arr (s.map continuous_subtypeVal) = routes j.val from this l
  intro i j
  obtain ⟨x,rfl⟩ := quotient_p.surjective i
  obtain ⟨y,rfl⟩ := quotient_p.surjective j
  exact along_V

theorem simple : SimplyConnectedSpace X := by
  have := connected
  exact TwoOpen.simple routes regular branch openU openV cover

end Monodromy.Singular.Octic
