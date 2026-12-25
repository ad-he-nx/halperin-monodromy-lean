module

public import ArbitraryMonodromy.RationalLift

@[expose] public section

/-! Extending a partial model map to targets with bounded cohomology. -/

noncomputable section
namespace Monodromy.PL.DGA.Minimal
variable {C A : DGA ℚ} {m n i : ℕ}

lemma extendHigher (f : (model C n).Hom A) (h : Subsingleton (A.H (n+3))) :
    ∃ g : (model C (n+1)).Hom A, ∀ i x, g.map i ((edge C n).map i x) = f.map i x := by
  let G := generators C n
  let e := Module.Free.chooseBasis ℚ G.V
  have hex (v : G.V) : ∃ t, A.d (n+2) t = f.map (n+3) (G.δ v) := by
    let x : A.Z (n+3) := ⟨_,show A.d (n+3) (f.map _ (G.δ v)) = 0 by
      rw [←f.map_d,G.closed,map_zero]⟩
    exact (A.zero_iff x).mp (h.elim _ _)
  choose t ht using fun a => hex (e a)
  have he : (A.d (n+2)).comp (e.constr ℚ t) = (f.map (n+3)).comp G.δ := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,ht]
    rfl
  let T : G.Test := ⟨A,f,e.constr ℚ t,DFunLike.congr_fun he⟩
  exact ⟨T.lift,fun _ _ => rfl⟩

/-- All obstructions to extending a map out of a finite stage live
in cohomology above the degrees of the new generators. -/
theorem extendFrom (f : (model C m).Hom A)
    (h : ∀ i, m+3 ≤ i → Subsingleton (A.H i)) :
    ∃ g : (limit C).Hom A, ∀ i x, g.map i ((inclusion C m).map i x) = f.map i x := by
  choose step hs using fun n (a : (model C (m+n)).Hom A) => extendHigher a (h _ (by omega))
  let t : ∀ n, (model C (m+n)).Hom A := Nat.rec f step
  have ht (n i) (x : (model C (m+n)).obj i) :
      (t (n+1)).map i ((edge C (m+n)).map i x) = (t n).map i x := hs n (t n) i x
  have hw {n l i} (e : n ≤ l) (x : (model C (m+n)).obj i) :
      (t l).map i ((between C (Nat.add_le_add_left e m)).map i x) = (t n).map i x := by
    induction l,e using Nat.le_induction with
    | base => rw [between_self]
    | succ l e ih =>
      rw [between_step C (Nat.add_le_add_left e m),ht,ih]
  let F (i : ℕ) := ((t i).map i).comp (view C (Nat.le_add_left i m))
  have lift {i l} (e : i ≤ l) (x : diagonal C i) :
      (t l).map i (view C (e.trans (Nat.le_add_left l m)) x) = F i x := by
    rw [← view_between C (Nat.le_add_left i m) (Nat.add_le_add_left e m),hw e]
    rfl
  let g : (limit C).Hom A := {
    map := F
    map_unit := by
      change (t 0).map 0 (view C _ (model C 0).unit) = A.unit
      rw [view_unit,Hom.map_unit]
    map_d := by
      intro i x
      change (t (i+1)).map (i+1) (view C _ (D C i x)) = _
      erw [view_D,Hom.map_d,lift (Nat.le_succ i)]
      rfl
    map_mul := by
      intro i j l e x y
      change (t l).map l (view C _ (times C i j l e x y)) = _
      erw [view_times,Hom.map_mul,lift (show i ≤ l by omega),lift (show j ≤ l by omega)]
      rfl }
  refine ⟨g,fun i x => ?_⟩
  change (t i).map i (view C _ (put C m i x)) = _
  rw [view_put C _ (Nat.le_add_right m i)]
  exact hw (Nat.zero_le i) x

end Monodromy.PL.DGA.Minimal

