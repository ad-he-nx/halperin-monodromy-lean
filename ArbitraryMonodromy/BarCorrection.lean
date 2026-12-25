module

public import ArbitraryMonodromy.BarReindex

/-! Local-to-global correction in the first possible nonzero degree.
An exact compatible boundary family can be made the restriction of a
single exact element. The argument iterates one degree lower on the
boundary of a representable. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

namespace System

variable (D : System S) {a : S.obj p} {b : S.obj q} {c : S.obj r}

def Vanishes (n : ℕ) :=
  ∀ (i : ℕ), i < n → ∀ {p : ℕ} (a : S.obj p), (D.obj a).Exact i

def trim (x : D.V a n) : D.Boundary a n :=
  fun _ _ f => D.pull (show S.face a f = _ from rfl) x

lemma trim_matches (x : D.V a n) : D.Matches (D.trim x) := by
  intro q h f r k g d e
  exact D.twice (show S.face a f = _ from rfl) _ (show S.face a g = _ from rfl) e _

def difference (v : D.Boundary a n) (x : D.V a n) : D.Boundary a n :=
  fun q h f => v q h f - D.trim x q h f

lemma diff_matches (v : D.Boundary a n) (hv : D.Matches v) (x : D.V a n) :
    D.Matches (D.difference v x) := by
  intro q h f r k g d e
  exact (map_sub _ (v q h f) (D.trim x q h f)).trans
    (congrArg₂ (·-·) (hv q h f r k g d e) (D.trim_matches x q h f r k g d e))

lemma corrected {v : D.Boundary a n} {x y : D.V a n}
    (hy : D.Restricts y (D.difference v x)) : D.Restricts (y+x) v := by
  intro q h f
  exact (map_add _ y x).trans ((congrArg (· + D.trim x q h f) (hy q h f)).trans
    (sub_add_cancel _ _))

theorem correction (n : ℕ) (ext : D.Extend) (low : D.Vanishes n)
    (a : S.obj p) (v : D.Boundary a n) (hv : D.Matches v)
    (bd : ∀ q h f, (D.obj (S.face a f)).bd (v q h f)) :
    ∃ x, (D.obj a).bd x ∧ D.Restricts x v := by
  induction n generalizing S p with
  | zero =>
    refine ⟨0,(D.obj a).bd_zero _,fun q h f => ?_⟩
    exact (map_zero _).trans (show v q h f = 0 from bd q h f).symm
  | succ n ih =>
    let U := D.delta a
    have hu : U.Extend := D.reindex_extend _ ext
    have l (i) (hi : i < n+1) {r} (s : (standard p).obj r) : (U.obj s).Exact i :=
      low i hi _
    let P (q) (f : (standard p).obj q) (x : U.V f n) :=
      ∀ h : q < p, (U.obj f).d n x = v q h f
    have stable : ∀ q r, q < r → ∀ (f : (standard p).obj q) (g : (standard p).obj r)
        (d : Ord r q) (e : (standard p).face f d = g) x,
        P q f x → P r g (U.pull e x) := by
      intro q r h f g d e x hx k
      have hh := lt_trans h k
      exact ((U.res d e).comm _ x).symm.trans ((congrArg ((U.res d e).app _)
        (hx hh)).trans (D.inDelta a v hv q hh r k f g d e))
    have step : ∀ q (f : (standard p).obj q) (w : U.Boundary f n), U.Matches w →
        (∀ r h d, P r ((standard p).face f d) (w r h d)) → ∃ x, P q f x ∧ U.Restricts x w := by
      intro q f w hw hp
      by_cases h : q < p
      · obtain ⟨x,hx⟩ : ∃ x, (U.obj f).d n x = v q h f := bd q h f
        have bz (r) (k : r<q) (d : Ord r q) :
            (U.obj ((standard p).face f d)).bd (U.difference w x r k d) := by
          apply l _ (Nat.lt_succ_self _)
          let g := (standard p).face f d
          have e : (standard p).face f d = g := rfl
          change (U.obj g).d n (w r k d - U.pull e x) = 0
          rw [map_sub,hp r k d (lt_trans k h)]
          apply sub_eq_zero.mpr
          exact (D.inDelta a v hv q h r (lt_trans k h) f g d e).symm.trans
            ((congrArg ((U.res d e).app _) hx.symm).trans ((U.res d e).comm _ x))
        obtain ⟨y,dy,ey⟩ := ih U (p:=q) hu (fun i hi => l i (by omega)) f
          _ (U.diff_matches w hw x) bz
        refine ⟨y+x,fun _ => ?_,U.corrected ey⟩
        rw [map_add,(U.obj f).bd_closed dy,zero_add,hx]
      · obtain ⟨x,hx⟩ := hu f n w hw
        exact ⟨x,fun h' => (h h').elim,hx⟩
    obtain ⟨z,hz,hp⟩ := U.assemble P stable step
    obtain ⟨x,hx⟩ := ext a n _ (D.ofDelta a z hz)
    refine ⟨_,⟨x,rfl⟩,fun q h f => ?_⟩
    exact ((D.res f (show S.face a f = _ from rfl)).comm _ x).trans
      ((congrArg ((D.obj _).d n) (hx q h f)).trans (hp q f h))

end System
end Monodromy.PL.Bar
