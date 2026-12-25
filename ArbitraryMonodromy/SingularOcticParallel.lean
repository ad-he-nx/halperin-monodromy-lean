module

public import ArbitraryMonodromy.SingularOcticLoops

@[expose] public section

/-! Descend the unique projected path class to each orbit. On the
regular part, parallelism along paths follows from covering space
lifting. -/

noncomputable section
namespace Monodromy.Singular.Octic
open MappingTorus TwoOpen CategoryTheory
open scoped unitInterval

lemma zero_fixed (g : G) : g • (0:T) = 0 := by
  obtain ⟨n,hn,h⟩ := powers g
  change g.val 0 = 0
  rw [← h]
  clear h hn
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Homeomorph.mul_apply,ih]
    ext i
    fin_cases i <;> simp [rot_apply]

def choosePath (y : T) : Path 0 y := by
  have := Circle.connected
  exact PathConnectedSpace.somePath _ _

def chooseLift (x : X) : T := (quotient_map.surjective x).choose

lemma chosen (x : X) : q (chooseLift x) = x := (quotient_map.surjective x).choose_spec

def sectionPath (x : X) : Path (q 0) x :=
  ((choosePath (chooseLift x)).map q.continuous).cast rfl (chosen x).symm

def routes (x : X) : Hom (q 0) x := arr (sectionPath x)

lemma routes_q {x : T} (p : Path 0 x) : routes (q x) = arr (p.map q.continuous) := by
  obtain ⟨g,hg⟩ := (fibres _ _).mp (chosen (q x))
  let r : Path 0 x :=
    ((choosePath (chooseLift (q x))).map (continuous_const_smul g)).cast
      (zero_fixed g).symm hg.symm
  have he : sectionPath (q x) = r.map q.continuous :=
    Path.ext (funext fun t => (q_smul g _).symm)
  exact (congrArg arr he).trans (unique r p)

lemma parallel {x y : T} (p : Path x y) :
    routes (q x) ≫ arr (p.map q.continuous) = routes (q y) := by
  let r := choosePath x
  rw [routes_q r,routes_q (r.trans p),Path.map_trans,comp]

lemma via_lift {a b : X} (p : Path a b) {x y : T} (r : Path x y)
    (e : ∀ t, q (r t) = p t) : routes a ≫ arr p = routes b := by
  have ha : q x = a := by simpa using e 0
  have hb : q y = b := by simpa using e 1
  subst a b
  have he : r.map q.continuous = p := Path.ext (funext e)
  rw [← he]
  exact parallel _

lemma regular : On routes U := by
  intro a b r h
  let p : C(I,U) := ⟨fun t => ⟨r t,h t⟩,r.continuous.subtype_mk _⟩
  let x : q ⁻¹' U := ⟨chooseLift (r 0),by
    change q (chooseLift (r 0)) ∈ U
    rw [chosen]
    exact h 0⟩
  let cov := covering (Set.Subset.rfl (s := U))
  have e : p 0 = U.restrictPreimage q x := Subtype.ext (chosen _).symm
  let s := cov.liftPath p x e
  let l : Path (s 0).val (s 1).val :=
    ⟨⟨fun t => (s t).val,continuous_subtypeVal.comp s.continuous⟩,rfl,rfl⟩
  exact via_lift r l (fun t => congrArg Subtype.val (congrFun (cov.liftPath_lifts p x e) t))

end Monodromy.Singular.Octic
