module

public import ArbitraryMonodromy.BarCone

/-! A surjective quasi-isomorphism has acyclic kernel. This remains
true when forming cones of a commutative square. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open CategoryTheory
variable {i j k n : ℕ}

namespace Cx.Map
variable {X Y Z W : Cx} (a : X.Map Z)

structure Good : Prop where
  onto (i : ℕ) : Function.Surjective (a.app i)
  zero (x : X.obj 0) : X.d 0 x = 0 → a.app 0 x = 0 → x = 0
  lift (i : ℕ) (x : X.obj (i+1)) : X.d (i+1) x = 0 → a.app (i+1) x = 0 →
    ∃ z, X.d i z = x ∧ a.app i z = 0

lemma bd_lift (onto : ∀ i, Function.Surjective (a.app i)) {z : Z.obj n} (b : Z.bd z) :
    ∃ x, X.bd x ∧ a.app n x = z := by
  cases n with
  | zero => exact ⟨0,X.bd_zero _,(map_zero _).trans (show z = 0 from b).symm⟩
  | succ n =>
    obtain ⟨y,rfl⟩ := b
    obtain ⟨u,rfl⟩ := onto n y
    exact ⟨_,⟨u,rfl⟩,a.comm _ _⟩

lemma good (onto : ∀ i, Function.Surjective (a.app i)) (q : a.Quasi) : a.Good where
  onto := onto
  zero x h e := q.inj 0 x h e
  lift n x dx ex := by
    obtain ⟨u,rfl⟩ := q.inj _ x dx (by rw [ex]; exact Z.bd_zero _)
    obtain ⟨v,dv,b⟩ := q.sur n (a.app _ u) ((a.comm _ _).symm.trans ex)
    obtain ⟨w,dw,ew⟩ := a.bd_lift onto b
    exact ⟨u-v+w,by rw [map_add,map_sub,dv,X.bd_closed dw,sub_zero,add_zero],
      by rw [map_add,map_sub,ew,sub_add_sub_cancel,sub_self]⟩

variable {a}
lemma Good.closed_lift (h : a.Good) (z : Z.obj n) (hz : Z.d n z = 0) :
    ∃ x, X.d n x = 0 ∧ a.app n x = z := by
  obtain ⟨x,rfl⟩ := h.onto _ z
  obtain ⟨v,dv,ev⟩ := h.lift n _ (X.dd n x) ((a.comm _ x).trans hz)
  exact ⟨x-v,by rw [map_sub,dv,sub_self],by rw [map_sub,ev,sub_zero]⟩

lemma Good.quasi (h : a.Good) : a.Quasi where
  inj n x dx b := by
    obtain ⟨w,dw,ew⟩ := a.bd_lift h.onto b
    have d : X.d n (x-w) = 0 := by rw [map_sub,dx,X.bd_closed dw,sub_zero]
    have e : a.app n (x-w) = 0 := by rw [map_sub,ew,sub_self]
    have b' : X.bd (x-w) := by
      cases n with
      | zero => exact h.zero _ d e
      | succ n => obtain ⟨z,dz,_⟩ := h.lift n _ d e; exact ⟨z,dz⟩
    simpa only [sub_add_cancel] using X.bd_add b' dw
  sur n y dy := by
    obtain ⟨x,dx,rfl⟩ := h.closed_lift y dy
    exact ⟨x,dx,by rw [sub_self]; exact Z.bd_zero _⟩

variable (f : X.Map Y) (g : Z.Map W) (a : X.Map Z) (b : Y.Map W)
    (comm : ∀ i x, b.app i (f.app i x) = g.app i (a.app i x))

def coneApp : ∀ n : ℕ, f.cone.obj n →ₗ[ℚ] g.cone.obj n
  | 0 => a.app 0
  | n+1 => (a.app (n+1)).prodMap (b.app n)

def coneMap (c : ∀ i x, b.app i (f.app i x) = g.app i (a.app i x)) :
    f.cone.Map g.cone where
  app := coneApp f g a b
  comm n x := by
    cases n with
    | zero => exact Prod.ext (a.comm 0 x) (c 0 x)
    | succ n =>
      change X.obj (n+1) × Y.obj n at x
      exact Prod.ext (a.comm _ x.1) (show b.app _ (f.app _ x.1 - Y.d n x.2) =
        g.app _ (a.app _ x.1) - W.d n (b.app n x.2) by rw [map_sub,c,b.comm])

theorem cone_good (ha : a.Good) (hb : b.Good) : (coneMap f g a b comm).Good where
  onto i := by
    cases i with
    | zero => exact ha.onto 0
    | succ i =>
      intro z
      change Z.obj (i+1) × W.obj i at z
      obtain ⟨x,hx⟩ := ha.onto _ z.1
      obtain ⟨y,hy⟩ := hb.onto _ z.2
      exact ⟨(x,y),Prod.ext hx hy⟩
  zero x dx h := ha.zero x ((f.cone_zero x).mp dx).1 h
  lift i v dv ev := by
    change X.obj (i+1) × Y.obj i at v
    obtain ⟨x,y⟩ := v
    obtain ⟨dx,h⟩ := (f.cone_cycle _ _).mp dv
    have ax : a.app _ x = 0 := congrArg Prod.fst ev
    have by' : b.app _ y = 0 := congrArg Prod.snd ev
    obtain ⟨z,rfl,az⟩ := ha.lift _ x dx ax
    have dy : Y.d i (f.app i z - y) = 0 := by rw [map_sub,← f.comm,h,sub_self]
    have ey : b.app i (f.app i z - y) = 0 := by rw [map_sub,comm,az,by',map_zero,sub_zero]
    cases i with
    | zero => exact ⟨z,Prod.ext rfl (sub_eq_zero.mp (hb.zero _ dy ey)),az⟩
    | succ i =>
      obtain ⟨w,dw,bw⟩ := hb.lift i _ dy ey
      exact ⟨(z,w),Prod.ext rfl (show f.app _ z - Y.d i w = y by rw [dw,sub_sub_cancel]),
        Prod.ext az bw⟩

end Cx.Map
end Monodromy.PL.Bar
