module

public import ArbitraryMonodromy.BarGoal
public import ArbitraryMonodromy.BarGlobal
public import ArbitraryMonodromy.FilteredDeckVertices
public import ArbitraryMonodromy.FilteredDeckGlobal
public import ArbitraryMonodromy.FilteredDeckBoundary

/-! Restrict the algebraic path module to a simplex by changing
scalars along the corresponding map on forms. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

variable {T : Shape} {M : DGA ℚ}
namespace Extension

variable (E : Extension M) (I : Frame E.F) (f : M.Hom S.forms) {a : S.obj p} {b : S.obj q}


abbrev atCell (a : S.obj p) := (S.cell a).pull.comp f

lemma cell_comm (g : Ord q p) (e : S.face a g = b) (i : ℕ) (x : M.obj i) :
    (restrict g).pull.map i ((atCell f a).map i x) = (atCell f b).map i x :=
  base_coherent S (f.map i x) p q a b g e

def localModule : System S where
  obj a := E.space I (atCell f a)
  res g e := E.res I _ (restrict g).pull (cell_comm f g e)
  self _ _ _ := rfl
  comp _ _ _ _ _ _ _ := rfl

def locate (a : S.obj p) : (E.space I f).Map ((E.localModule I f).obj a) :=
  E.res I f (S.cell a).pull (t:=atCell f a) (fun _ _ => rfl)

theorem lm_vertices (hr : M.Reduced) : (E.localModule I f).Vertices := by
  intro p a g
  let e : S.face a g = _ := rfl
  apply Cx.Map.good
  · intro n y
    change I.Pack (standard 0).forms n at y
    let h := (restrict g).pull_surjective (restrict_inj g)
    choose u hu using h
    exact ⟨fun i j e a => u i (y i j e a),funext fun i => funext fun _ =>
      funext fun _ => funext fun _ => hu i _⟩
  · exact E.res_quasi I _ hr (restrict g).pull (cell_comm f g e)
      ((chain_iff _).mpr (restrict_quasi g))

theorem lm_extend : (E.localModule I f).Extend := by
  intro p a n v hv
  have aux (i j : ℕ) (e : PLift (i+j=n)) (l : Fin (I.dim j)) :
      ∃ x : (standard p).forms.obj i,
        ∀ q h (g : Ord q p), (restrict g).pull.map i x = v q h g i j e l := by
    refine base_extend S a i (fun q h g => v q h g i j e l) ?_
    intro q h g r k t d w
    exact congrArg (fun x : I.Pack (standard r).forms n => x i j e l) (hv q h g r k t d w)
  choose x hx using aux
  exact ⟨x,fun q h g => funext fun i => funext fun j => funext fun e =>
    funext fun l => hx i j e l q h g⟩

theorem lm_inj {x y : (E.space I f).obj n}
    (h : ∀ p (a : S.obj p), (E.locate I f a).app n x = (E.locate I f a).app n y) : x=y := by
  change I.Pack S.forms n at x y
  funext i j e l
  exact base_inj S fun p a =>
    congrArg (fun x : I.Pack (standard p).forms n => x i j e l) (h p a)

theorem lm_onto (v : (E.localModule I f).Values n) (hv : (E.localModule I f).Coherent v) :
    ∃ x : (E.space I f).obj n, ∀ p (a : S.obj p), (E.locate I f a).app n x = v p a := by
  have aux (i j : ℕ) (e : PLift (i+j=n)) (l : Fin (I.dim j)) :
      ∃ x : S.forms.obj i, ∀ p (a : S.obj p), (S.cell a).pull.map i x = v p a i j e l := by
    refine base_surj S (v:=fun p a => v p a i j e l) ?_
    intro p q a b g w
    exact congrArg (fun x : I.Pack (standard q).forms n => x i j e l) (hv p q a b g w)
  choose x hx using aux
  exact ⟨x,fun p a => funext fun i => funext fun j => funext fun e =>
    funext fun l => hx i j e l p a⟩

def globalModule (hr : M.Reduced) : Global (E.localModule I f) (E.space I f) where
  loc := E.locate I f
  ext := E.lm_extend I f
  vert := E.lm_vertices I f hr
  inj := E.lm_inj I f
  onto := E.lm_onto I f

end Extension

def globalLift (π : T.Hom S)
    (hq : ∀ {p q : ℕ} (a : S.obj p) (f : Ord q p), (Fibre.sub π a f).pull.QuasiIso) :
    Global (liftSystem π) (co T.forms) where
  loc a := chain (Fibre.snd π a).pull
  ext := lift_extend π
  vert := lift_vertices π hq
  inj h := lift_inj π h
  onto _ h := lift_surj π h

end Monodromy.PL.Bar
