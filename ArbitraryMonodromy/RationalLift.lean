module

public import ArbitraryMonodromy.SingularGradedFree
public import ArbitraryMonodromy.FilteredGeneratorLift

@[expose] public section

/-! Extending a lift through all free stages and assembling it on the diagonal. -/

noncomputable section
namespace Monodromy.PL.DGA.Minimal
variable {k : Type} [Field k] (B : DGA k) {T C : DGA k}
  (h : B.unit ≠ 0) (q : T.Hom C) (hq : q.QuasiIso) (s : q.Onto) (f : (limit B).Hom C)

def initialLift : B.seed.Hom T where
  map := (seedHom B T h).map
  map_mul := (seedHom B T h).map_mul
  map_unit := (seedHom B T h).map_unit
  map_d i x := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := B.seed_reduced.degreeZero x
      rw [map_smul,B.seed.closed,smul_zero,map_zero,map_smul,GradedHom.map_unit,
        map_smul,T.closed,smul_zero]
    | succ i => rw [B.seed_pos (by omega) x,map_zero,map_zero,map_zero,map_zero]

structure Up (n : ℕ) where
  g : (model B n).Hom T
  comm (i : ℕ) (x : (model B n).obj i) :
    q.map i (g.map i x) = f.map i ((inclusion B n).map i x)

def initialModel : (model B 0).Hom T := initialLift B h

def start : Up B q f 0 where
  g := initialModel B h
  comm i x := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := (reduced B 0).degreeZero x
      rw [map_smul,Hom.map_unit,map_smul,Hom.map_unit,map_smul,Hom.map_unit,map_smul,Hom.map_unit]
    | succ i =>
      have hx : x = 0 := B.seed_pos (by omega) x
      rw [hx,map_zero,map_zero,map_zero,map_zero]

include hq s in
lemma Up.next {n} (a : Up B q f n) :
    ∃ b : Up B q f (n+1), ∀ i x, b.g.map i ((edge B n).map i x) = a.g.map i x := by
  obtain ⟨g,hg,hg'⟩ := (generators B n).lift_extension q hq s
    (f.comp (inclusion B (n+1))) a.g (by
      intro i x
      change _ = f.map i ((inclusion B _).map i ((edge B n).map i x))
      rw [inclusion_edge,a.comm])
  exact ⟨⟨g,hg⟩,hg'⟩

include h in
theorem cofibrant : (limit B).Cofibrant := by
  intro T' C' p hp r u
  choose step hs using fun n (a : Up B p u n) => Up.next B p hp r u a
  let t : ∀ n, Up B p u n := Nat.rec (start B h p u) step
  have ht (n i) (x : (model B n).obj i) :
      (t (n+1)).g.map i ((edge B n).map i x) = (t n).g.map i x := hs n (t n) i x
  have hw {n m i} (e : n ≤ m) (x : (model B n).obj i) :
      (t m).g.map i ((between B e).map i x) = (t n).g.map i x := by
    induction m,e using Nat.le_induction with
    | base => rw [between_self]
    | succ m e ih => rw [between_step B e,ht,ih]
  let g : (limit B).Hom T' := {
    map := fun i => (t i).g.map i
    map_unit := (t 0).g.map_unit
    map_d := by
      intro i x
      change (t (i+1)).g.map (i+1) ((model B (i+1)).d i
        ((between B (Nat.le_succ i)).map i x)) = _
      erw [Hom.map_d,hw]
      rfl
    map_mul := by
      intro i j l e x y
      change (t l).g.map l ((model B l).mul i j l e
        ((between B (by omega : i ≤ l)).map i x) ((between B (by omega : j ≤ l)).map j y)) = _
      erw [Hom.map_mul,hw,hw]
      rfl }
  refine ⟨g,fun i x => ?_⟩
  have he : (inclusion B i).map i x = x := by
    apply view_inj B (le_refl i)
    erw [view_inclusion B (le_refl i) (le_refl i)]
    rfl
  exact ((t i).comm i x).trans (congrArg _ he)

end Monodromy.PL.DGA.Minimal

