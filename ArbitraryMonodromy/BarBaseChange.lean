module

public import ArbitraryMonodromy.BarTriangular

/-! Base change preserves quasi-isomorphisms. Successively remove the
highest fibre terms of a cycle in the cone of the comparison. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {M A B C : DGA ℚ} {n i j l r s : ℕ}

namespace Extension
variable (E : Extension M) (I : Frame E.F) (f : M.Hom A)


def space : Cx := ⟨fun n => ModuleCat.of ℚ (I.Pack A n),E.diff I f,E.square I f⟩

def res (g : A.Hom B) {t : M.Hom B} (h : ∀ i x, g.map i (f.map i x) = t.map i x) :
    (E.space I f).Map (E.space I t) := ⟨I.map g,E.natural I f g h⟩

variable (hr : M.Reduced) (g : A.Hom B) {t : M.Hom B}
    (h : ∀ i x, g.map i (f.map i x) = t.map i x)
    (qg : (chain g).Quasi)

include hr qg

lemma top_zero (x : I.Pack A n) (dx : E.diff I f n x = 0)
    (hx : I.Below (I.map g n x) n) : I.Below x n := by
  have b : I.Below x (n+1) := fun i j e l => by omega
  apply b.down (Nat.zero_add _)
  intro a
  have hv := E.pr_diff I f hr (Nat.zero_add _) b a
  rw [dx,map_zero] at hv
  exact qg.inj 0 _ hv.symm (hx _ _ (Nat.zero_add _) le_rfl a)

lemma remove_row (e : i+j=n) (x : I.Pack A (n+1)) (y : I.Pack B n)
    (dx : E.diff I f (n+1) x = 0) (hy : I.map g (n+1) x = E.diff I t n y)
    (bx : I.Below x (j+1)) (by' : I.Below y (j+1)) :
    ∃ z : I.Pack A n, I.Below (x-E.diff I f n z) j ∧
      ∃ w : I.Pack B n, I.Below w j ∧
        (E.space I t).bd (i:=n) (I.map g n z - y + w) := by
  have e' : i+1+j=n+1 := by omega
  have aux (a : Fin (I.dim j)) : ∃ v, A.d i v = I.pr A e' a x ∧
      (co B).bd (i:=i) (g.map i v - I.pr B e a y) := by
    have d := E.pr_diff I f hr e' bx a
    rw [dx,map_zero] at d
    have eq := E.pr_diff I t hr e by' a
    rw [← hy,Frame.pr_map] at eq
    exact ((chain g).cone_bd _ _).mp (((chain g).cone_exact.mpr qg) (i+1) _
      (((chain g).cone_cycle _ _).mpr ⟨d.symm,eq⟩))
  choose v dv bv using aux
  let z := I.row e v
  have bz := I.row_below e v
  have bxz := bx.sub (E.diff_below I f hr bz)
  refine ⟨z,bxz.down e' (fun a => ?_),?_⟩
  · rw [map_sub,E.pr_diff I f hr e bz,Frame.pr_row,dv,sub_self]
  have bc := (bz.map g).sub by'
  let c := I.map g n z - y
  have H (a : Fin (I.dim j)) : (co B).bd (i:=i) (I.pr B e a c) := by
    unfold c z
    rw [map_sub,Frame.pr_map,Frame.pr_row]
    exact bv a
  cases i with
  | zero =>
    refine ⟨-c,?_,?_⟩
    · intro p q eq le a
      rw [map_neg,bc.down e H p q eq le,neg_zero]
    · change (E.space I t).bd (i:=n) (c + -c)
      rw [add_neg_cancel]
      exact Cx.bd_zero _ _
  | succ i =>
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    have H' (a) : ∃ w, B.d i w = I.pr B e a c := H a
    choose w hw using H'
    have em : i+j=m := by omega
    let u := I.row em w
    have bu := I.row_below em w
    refine ⟨E.diff I t m u - c,((E.diff_below I t hr bu).sub bc).down e ?_,u,?_⟩
    · intro a
      rw [map_sub,E.pr_diff I t hr em bu,Frame.pr_row,hw,sub_self]
    · change E.diff I t m u = c + (E.diff I t m u - c)
      abel

include h in
lemma descend (x : I.Pack A (n+1)) (y : I.Pack B n)
    (dx : E.diff I f (n+1) x = 0) (hy : I.map g (n+1) x = E.diff I t n y)
    (k : ℕ) (hk : k ≤ n+1) (bx : I.Below x k) (by' : I.Below y k) :
    ∃ z : I.Pack A n, E.diff I f n z = x ∧ (E.space I t).bd (i:=n) (I.map g n z - y) := by
  induction k generalizing x y with
  | zero => exact ⟨0,(map_zero _).trans bx.zero.symm,by
      rw [by'.zero,map_zero,sub_zero]; exact Cx.bd_zero _ _⟩
  | succ k ih =>
    obtain ⟨z,bxz,w,bw,bd⟩ := E.remove_row I f hr g qg (by omega : n-k+k=n) x y dx hy bx by'
    have dd : E.diff I f _ (x-E.diff I f n z) = 0 := by
      rw [map_sub,dx,E.square,sub_zero]
    have eq : I.map g _ (x-E.diff I f n z) = E.diff I t n w := by
      have hb : E.diff I t n (I.map g n z - y + w) = 0 := Cx.bd_closed _ bd
      rw [map_add,map_sub] at hb
      rw [map_sub,hy,E.natural I f g h]
      exact sub_eq_iff_eq_add.mpr (by rw [eq_neg_of_add_eq_zero_right hb]; abel)
    obtain ⟨a,da,ba⟩ := ih _ _ dd eq (by omega) bxz bw
    refine ⟨a+z,by rw [map_add,da,sub_add_cancel],?_⟩
    have he : I.map g n (a+z) - y = (I.map g n a - w) + (I.map g n z - y + w) := by
      rw [map_add]; abel
    rw [he]
    exact Cx.bd_add _ ba bd

include h in
theorem res_quasi : (E.res I f g h).Quasi := by
  rw [← Cx.Map.cone_exact]
  intro n v hv
  cases n with
  | zero =>
    obtain ⟨dx,hx⟩ := ((E.res I f g h).cone_zero _).mp hv
    exact (E.top_zero I f hr g qg v dx (by
      change I.map g 0 v = 0 at hx
      rw [hx]; exact fun _ _ _ _ _ => map_zero _)).zero
  | succ n =>
    change I.Pack A (n+1) × I.Pack B n at v
    obtain ⟨x,y⟩ := v
    obtain ⟨dx,hy⟩ := ((E.res I f g h).cone_cycle _ _).mp hv
    have by' : I.Below y (n+1) := fun i j e l => by omega
    have bx := E.top_zero I f hr g qg x dx (by
      change I.map g _ x = E.diff I t n y at hy
      rw [hy]; exact E.diff_below I t hr by')
    exact ((E.res I f g h).cone_bd _ _).mpr
      (E.descend I f hr g h qg x y dx hy _ le_rfl bx by')

end Extension
end Monodromy.PL.Bar
