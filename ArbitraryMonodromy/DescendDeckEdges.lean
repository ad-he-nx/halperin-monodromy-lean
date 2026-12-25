module

public import ArbitraryMonodromy.DescendDeckTriangle

@[expose] public section

/-! Edges in the labelled complex carry their initial label. Prescribing
the two endpoint labels prescribes the relative homotopy class of the
underlying path. Hence three compatible edges form a triangle. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LocalSystems LocalSystems.SimplexData Fib.RelativeRead Convexity CategoryTheory
variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (b : X)

lemma loop_injective {x y : FundamentalGroupoid X} :
    Function.Injective (loop b (x := x) (y := y)) := by
  intro f g h
  have he := congrArg CategoryTheory.End.asHom h
  change (path b x).hom ≫ f ≫ (path b y).inv = (path b x).hom ≫ g ≫ (path b y).inv at he
  exact (cancel_mono (path b y).inv).mp ((cancel_epi (path b x).hom).mp he)

lemma loop_surjective (x y : FundamentalGroupoid X) :
    Function.Surjective (loop b (x := x) (y := y)) := by
  intro g
  refine ⟨(path b x).inv ≫ g.asHom ≫ (path b y).hom,?_⟩
  apply CategoryTheory.End.ext
  change (path b x).hom ≫ ((path b x).inv ≫ g.asHom ≫ (path b y).hom) ≫ (path b y).inv = _
  simp

abbrev depart (s : Simplex X 1) := s (StdSimplex.single 0)
abbrev arrive (s : Simplex X 1) := s (StdSimplex.single 1)

def period (s : Simplex X 1) := turn b s (omitAt 0 0)

lemma period_path {x y : X} (p : Path x y) :
    period b (asSimplex p) =
      loop b (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)) := by
  rw [period,show omitAt 0 0 = vertex 1 by ext i;fin_cases i;rfl,turn_path]

omit [PathConnectedSpace X] in
lemma depart_path {x y : X} (p : Path x y) : depart (asSimplex p) = x := asSimplex_source p
omit [PathConnectedSpace X] in
lemma arrive_path {x y : X} (p : Path x y) : arrive (asSimplex p) = y := asSimplex_target p

lemma edges (x y : X) (g : G b) :
    ∃ s : Simplex X 1, depart s = x ∧ arrive s = y ∧ period b s = g := by
  obtain ⟨f,rfl⟩ := loop_surjective b ⟨x⟩ ⟨y⟩ g
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient x y from f)
  refine ⟨asSimplex p,depart_path p,arrive_path p,?_⟩
  rw [period_path,hp]

lemma source_face (s : Simple b 1) : face b s (omitAt 0 1) =
    (ContinuousMap.const _ (depart s.1),s.2) := by
  rw [face,turn_last,one_mul,show omitAt 0 1 = vertex 0 by ext i;fin_cases i;rfl,onDelta_vertex]
  rfl

lemma target_face (s : Simple b 1) : face b s (omitAt 0 0) =
    (ContinuousMap.const _ (arrive s.1),period b s.1*s.2) := by
  rw [face,show omitAt 0 0 = vertex 1 by ext i;fin_cases i;rfl,onDelta_vertex]
  change (_,turn b s.1 (vertex 1) * s.2) = _
  rw [period,show omitAt 0 0 = vertex 1 by ext i;fin_cases i;rfl]
  rfl

lemma sides {x y z : X} (p : Path x y) (q : Path y z) (r : Path x z)
    (h : period b (asSimplex q) * period b (asSimplex p) = period b (asSimplex r)) :
    ∃ t : Simplex X 2, t.comp (Scalar.tri 2) = asSimplex p ∧
      t.comp (Scalar.tri 1) = asSimplex r ∧ t.comp (Scalar.tri 0) = asSimplex q := by
  rw [period_path,period_path,period_path,←loop_comp] at h
  have he : r.Homotopic (p.trans q) :=
    Path.Homotopic.Quotient.eq.mp ((loop_injective b h).symm)
  obtain ⟨F⟩ := he
  exact ⟨Triangle.fill F,Triangle.fill_two F,Triangle.fill_one F,Triangle.fill_zero F⟩

lemma fill_edges (u v w : Simplex X 1)
    (h₀ : depart u = depart v) (h₁ : arrive u = depart w) (h₂ : arrive w = arrive v)
    (h : period b w * period b u = period b v) :
    ∃ t : Simplex X 2, t.comp (Scalar.tri 2) = u ∧
      t.comp (Scalar.tri 1) = v ∧ t.comp (Scalar.tri 0) = w := by
  let p := Scalar.toPath u
  let q := (Scalar.toPath w).cast h₁ rfl
  let r := (Scalar.toPath v).cast h₀ h₂
  have hp : asSimplex p = u := Scalar.path_simplex _
  have hq : asSimplex q = w := Scalar.path_simplex _
  have hr : asSimplex r = v := Scalar.path_simplex _
  have hs := sides b p q r (by rw [hp,hq,hr]; exact h)
  rwa [hp,hq,hr] at hs

lemma turn_triangle (t : Simplex X 2) :
    turn b t (omitAt 1 0) = period b (t.comp (Scalar.tri 2)) := by
  rw [turn_zero,show firstEdge 1 = omitAt 1 2 by ext i;fin_cases i <;> rfl,period,
    show omitAt 0 0 = vertex 1 by ext i;fin_cases i;rfl]

end Monodromy.Singular.Deck
