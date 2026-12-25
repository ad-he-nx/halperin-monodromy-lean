module

public import ArbitraryMonodromy.BarTransport

/-! A compatible cohomology class in the lowest possible degree is
represented by an actual compatible cocycle. Consequently, global
acyclicity forces acyclicity at each vertex over a simply connected base. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

namespace System

variable {D : System S} {a : S.obj p} {b : S.obj q} {v : S.obj 0}
    {z : D.Layer n 0} (h : D.Vertices)

lemma Represents.restrict {x : D.V a n} (hx : D.Represents z x)
    {f : Ord q p} (e : S.face a f = b) : D.Represents z (D.pull e x) := by
  refine ⟨(D.res f e).closed hx.1,fun g w k => ?_⟩
  rw [D.twice e k (compose e k) rfl]
  exact hx.2 _ _ _

lemma Represents.add {x y : D.V a n} (hx : D.Represents z x)
    (hy : (D.obj a).bd y) : D.Represents z (y+x) := by
  refine ⟨by rw [map_add,(D.obj a).bd_closed hy,hx.1,add_zero],fun f w e => ?_⟩
  have he : D.pull e (y+x) = D.pull e y + D.pull e x := map_add _ _ _
  rw [he,add_sub_assoc]
  exact (D.obj w).bd_add ((D.res f e).boundary hy) (hx.2 _ _ _)

include h

lemma Represents.difference {x y : D.V a n} (hx : D.Represents z x)
    (hy : D.Represents z y) : (D.obj a).bd (x-y) := by
  let e : S.face a (head p) = S.face a (head p) := rfl
  apply h.equal e hx.1 hy.1
  have hh := (D.obj _).bd_sub (hx.2 _ _ e) (hy.2 _ _ e)
  rwa [sub_sub_sub_cancel_right] at hh

lemma realize (ex : D.Extend) (low : D.Vanishes n) (hz : D.Consistent z)
    (dz : ∀ w, (D.obj w).d n (z w) = 0) :
    ∃ x : D.Values n, D.Coherent x ∧ ∀ p a, D.Represents z (x p a) := by
  refine D.assemble (fun p a x => D.Represents z x)
    (fun _ _ _ _ _ _ e _ hx => hx.restrict e) ?_
  intro p a w hw hp
  obtain ⟨x,hx⟩ := represent h hz dz a
  obtain ⟨y,by',hy⟩ := D.correction n ex low a _ (D.diff_matches w hw x)
    (fun q k f => Represents.difference h (hp q k f)
      (hx.restrict (show S.face a f = _ from rfl)))
  exact ⟨_,hx.add by',D.corrected hy⟩

variable (based : S.Based v)
include based

theorem first_edge (ex : D.Extend) (low : D.Vanishes n)
    (glob : ∀ x : D.Values n, D.Coherent x → (∀ p a, (D.obj a).d n (x p a) = 0) →
      ∀ w, (D.obj (p:=0) w).bd (x 0 w)) : (D.obj v).Exact n := by
  intro x dx
  choose edge init last using based.1
  choose lift dl el using fun w => (h.good (init w)).closed_lift x dx
  let z : D.Layer n 0 := fun w => D.pull (last w) (lift w)
  have dz (w : S.obj 0) : (D.obj w).d n (z w) = 0 := (D.res _ _).closed (dl w)
  have hz : D.Consistent z := by
    intro c u w l r
    obtain ⟨t,a,b,d⟩ := based.2 (edge u) (edge w) c (init u) (init w)
      ((last u).trans l.symm) ((last w).trans r.symm)
    exact triangle h x _ _ _ (init u) (init w) (last u) (last w) l r
      (dl u) (dl w) (el u) (el w) t a b d
  obtain ⟨s,hs,rs⟩ := realize h ex low hz dz
  have bs := glob s hs (fun p a => (rs p a).1) v
  have bb := (rs 0 v).2 _ _ (S.face_id v)
  have hb := (D.obj v).bd_sub ((D.res _ (S.face_id v)).boundary bs) bb
  unfold pull at hb
  rw [sub_sub_cancel] at hb
  have bl := (h.good (last v)).quasi.inj n _ (dl v) hb
  rw [← el v]
  exact (D.res _ _).boundary bl

theorem acyclic (ex : D.Extend)
    (glob : ∀ n (x : D.Values n), D.Coherent x → (∀ p a, (D.obj a).d n (x p a) = 0) →
      ∀ w, (D.obj (p:=0) w).bd (x 0 w)) (n : ℕ) (s : S.obj p) :
    (D.obj s).Exact n := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    have hv := first_edge h based ex (n:=n) (fun i hi => ih i hi) (glob n)
    have hw (w : S.obj 0) : (D.obj w).Exact n := by
      intro x dx
      obtain ⟨a,e,d⟩ := based.1 w
      obtain ⟨y,dy,rfl⟩ := (h.good d).closed_lift x dx
      exact (D.res _ d).boundary ((h.good e).quasi.inj n y dy
        (hv _ ((D.res _ e).closed dy)))
    intro x dx
    exact (h s (head p)).quasi.inj _ x dx
      (hw _ _ ((D.res (head p) (show S.face s (head p) = _ from rfl)).closed dx))

end System
end Monodromy.PL.Bar
