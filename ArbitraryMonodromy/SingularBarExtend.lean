module

public import ArbitraryMonodromy.SingularBarBase

@[expose] public section

/-! Any morphism from the base to an acyclic DGA extends over
the path algebra. At stage n, the correction term is already
determined and the remaining cycle has a linear primitive. -/

noncomputable section
namespace Monodromy.PL.Bar.Path
open DGA.Minimal

variable (B : DGA ℚ) (hb : B.unit ≠ 0) {n m i j l : ℕ} (T : DGA ℚ)
  (ht : ∀ i, Subsingleton (T.H (i+1))) (f : (limit B).Hom T)

include ht in
lemma primitive {V : Type} [AddCommGroup V] [Module ℚ V]
    (x : V →ₗ[ℚ] T.obj (n+1)) (hx : ∀ v, T.d _ (x v) = 0) :
    ∃ b : V →ₗ[ℚ] T.obj n, ∀ v, T.d _ (b v) = x v := by
  let e := Module.Free.chooseBasis ℚ V
  have he (a : Module.Free.ChooseBasisIndex ℚ V) : ∃ t, T.d _ t = x (e a) := by
    let z : T.Z (n+1) := ⟨x (e a),hx _⟩
    exact (T.zero_iff z).mp ((ht n).elim _ _)
  choose t h using he
  have hd : (T.d _).comp (e.constr ℚ t) = x := by
    apply e.ext
    intro a
    rw [LinearMap.comp_apply,Module.Basis.constr_basis,h]
  exact ⟨e.constr ℚ t,DFunLike.congr_fun hd⟩

structure Partial (n : ℕ) where
  p : (total B).Hom T
  comm (i : ℕ) (x : (model B n).obj i) :
    p.map i ((steps B hb n).inc.map i x) = f.map i ((inclusion B n).map i x)

def partialZero : Partial B hb T f 0 where
  p := Disk.lift (W B) T (fun _ => 0)
  comm i x := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := (reduced B 0).degreeZero x
      rw [map_smul,DGA.Hom.map_unit,map_smul,DGA.Hom.map_unit,
        map_smul,DGA.Hom.map_unit,map_smul,DGA.Hom.map_unit]
    | succ i =>
      have hx : x = 0 := B.seed_pos (by omega) x
      rw [hx,map_zero,map_zero,map_zero,map_zero]

include ht in
lemma partialStep (a : Partial B hb T f n) :
    ∃ b : Partial B hb T f (n+1), ∀ i x, x ∈ Disk.below (W B) n i → b.p.map i x = a.p.map i x := by
  let z : W B n →ₗ[ℚ] T.obj (n+2) :=
    (f.map _).comp (generator B n) - (a.p.map _).comp (correction B hb n)
  have hz (v : W B n) : T.d _ (z v) = 0 := by
    change T.d _ (f.map _ (generator B n v) - a.p.map _ ((steps B hb n).correction v)) = 0
    rw [map_sub,← f.map_d,generator_d,← a.p.map_d,Step.correction_d,a.comm,sub_self]
  obtain ⟨u,hu⟩ := primitive T ht z hz
  let y : ∀ j, W B j →ₗ[ℚ] T.obj (j+1) := fun j => (a.p.map _).comp (Disk.y (W B) j)
  let p := Disk.lift (W B) T (Function.update y n u)
  have stable (i : ℕ) (x : (total B).obj i) (hx : x ∈ Disk.below (W B) n i) :
      p.map _ x = a.p.map _ x := by
    refine Disk.agree_hom _ _ _ ?_ hx
    intro j hj v
    rw [Disk.lift_y,Function.update_of_ne (ne_of_lt hj)]
    rfl
  refine ⟨⟨p,?_⟩,stable⟩
  intro i x
  induction i,x using (generators B n).induction with
  | base i x =>
    change p.map _ ((steps B hb (n+1)).inc.map i ((edge B n).map i x)) =
      f.map _ ((inclusion B (n+1)).map i ((edge B n).map i x))
    rw [inc_edge,inclusion_edge,stable i _ ((steps B hb n).low i x),a.comm]
  | gen v =>
    change p.map _ (Disk.x (W B) n v + correction B hb n v) = f.map _ (generator B n v)
    rw [map_add,Disk.lift_x,Function.update_self,hu,stable _ _ (correction_low B hb v)]
    exact sub_add_cancel _ _
  | add i x y hx hy => erw [map_add ((steps B hb (n+1)).inc.map i),map_add,map_add,map_add,hx,hy]
  | smul i c x hx => erw [map_smul ((steps B hb (n+1)).inc.map i),map_smul,map_smul,map_smul,hx]
  | mul i j l e x y hx hy =>
    erw [(steps B hb (n+1)).inc.map_mul,p.map_mul,(inclusion B _).map_mul,f.map_mul,hx,hy]

include ht in
theorem extends_to : ∃ p : (total B).Hom T, ∀ i x, p.map i ((base B hb).map i x) = f.map i x := by
  choose step hs using fun n (a : Partial B hb T f n) => partialStep B hb T ht f a
  let q : ∀ n : ℕ, Partial B hb T f n := Nat.rec (partialZero B hb T f) step
  have stable {n m i} (e : n ≤ m) {a : (total B).obj i} (ha : a ∈ Disk.below (W B) n i) :
      (q m).p.map i a = (q n).p.map i a := by
    induction m,e using Nat.le_induction with
    | base => rfl
    | succ m e ih => exact (hs m (q m) i a (Disk.below_mono _ e ha)).trans ih
  let p := Disk.lift (W B) T (fun j => ((q (j+1)).p.map _).comp (Disk.y (W B) j))
  refine ⟨p,fun i x => ?_⟩
  have hp (n j : ℕ) (a : (total B).obj j) (ha : a ∈ Disk.below (W B) n j) :
      p.map j a = (q n).p.map j a := by
    refine Disk.agree_hom _ _ _ ?_ ha
    intro r hr v
    exact (stable hr (Disk.below_y (W B) (Nat.lt_succ_self r) v)).symm
  obtain ⟨z,rfl⟩ := (inclusion_bij B (n := i) (i := i) (by omega)).2 x
  rw [base_inclusion,hp i _ _ ((steps B hb i).low i z),(q i).comm]

end Monodromy.PL.Bar.Path
