module

public import ArbitraryMonodromy.SingularBarStage

@[expose] public section

/-! The inclusion of the minimal algebra in the path algebra. -/

noncomputable section
namespace Monodromy.PL.Bar.Path
open DGA.Minimal

variable (B : DGA ℚ) (hb : B.unit ≠ 0) {n m i j l : ℕ}

def steps : ∀ n : ℕ, Step B n
  | 0 => start B hb
  | n+1 => (steps n).next

abbrev correction (n : ℕ) := (steps B hb n).correction

lemma correction_low (v : W B n) :
    correction B hb n v ∈ Disk.below (W B) n (n+2) :=
  (steps B hb n).correction_low v

lemma inc_edge (x : (model B n).obj i) :
    (steps B hb (n+1)).inc.map i ((edge B n).map i x) = (steps B hb n).inc.map i x :=
  (steps B hb n).next_edge x

lemma inc_between (e : n ≤ m) (x : (model B n).obj i) :
    (steps B hb m).inc.map i ((between B e).map i x) = (steps B hb n).inc.map i x := by
  induction m,e using Nat.le_induction with
  | base => rw [between_self]
  | succ m e ih => rw [between_step B e,inc_edge,ih]

def base : (limit B).Hom (total B) where
  map i := (steps B hb i).inc.map i
  map_unit := (steps B hb 0).inc.map_unit
  map_d i x := by
    change (steps B hb (i+1)).inc.map (i+1) ((model B (i+1)).d i
      ((between B (Nat.le_succ i)).map i x)) = _
    erw [DGA.Hom.map_d,inc_between]
    rfl
  map_mul i j l e x y := by
    change (steps B hb l).inc.map l ((model B l).mul i j l e
      ((between B (by omega : i ≤ l)).map i x) ((between B (by omega : j ≤ l)).map j y)) = _
    erw [DGA.Hom.map_mul,inc_between,inc_between]
    rfl

lemma base_inclusion (x : (model B n).obj i) :
    (base B hb).map i ((inclusion B n).map i x) = (steps B hb n).inc.map i x := by
  change (steps B hb i).inc.map i (put B n i x) = _
  rw [← inc_between B hb (le_max_left i n)]
  change (steps B hb (max i n)).inc.map i (view B _ (put B n i x)) = _
  rw [view_put B _ (le_max_right i n),inc_between]

lemma base_gen (v : W B n) :
    (base B hb).map (n+2) (generator B n v) = Disk.x (W B) n v + correction B hb n v :=
  (base_inclusion B hb (n := n+1) (i := n+2) ((generators B n).generator v)).trans
    ((steps B hb n).next_gen v)

lemma base_kills (hi : 0 < i) (x : (limit B).obj i) :
    (Disk.descend (W B)).map i ((base B hb).map i x) = 0 :=
  (steps B hb i).pos i hi x

variable {T : DGA ℚ}

theorem base_ext (f g : (limit B).GradedHom T)
    (h : ∀ n v, f.map _ (generator B n v) = g.map _ (generator B n v))
    (i : ℕ) (a : (limit B).obj i) : f.map i a = g.map i a := by
  have he (n i : ℕ) (x : (model B n).obj i) :
      f.map i ((inclusion B n).map i x) = g.map i ((inclusion B n).map i x) := by
    induction n generalizing i with
    | zero =>
      cases i with
      | zero =>
        obtain ⟨c,rfl⟩ := (reduced B 0).degreeZero x
        rw [map_smul,DGA.Hom.map_unit,map_smul,f.map_unit,map_smul,g.map_unit]
      | succ i =>
        have hx : x = 0 := B.seed_pos (by omega) x
        rw [hx,map_zero,map_zero,map_zero]
    | succ n ih =>
      induction i,x using (generators B n).induction with
      | base i x =>
        exact (congrArg (f.map i) (inclusion_edge B n i x)).trans
          ((ih i x).trans (congrArg (g.map i) (inclusion_edge B n i x).symm))
      | gen v => exact h n v
      | add i x y hx hy => erw [map_add,map_add,map_add,hx,hy]
      | smul i c x hx => erw [map_smul,map_smul,map_smul,hx]
      | mul i j l e x y hx hy =>
        erw [(inclusion B _).map_mul,f.map_mul,g.map_mul,hx,hy]
  obtain ⟨x,rfl⟩ := (inclusion_bij B (n := i) (i := i) (by omega)).2 a
  exact he i i x

end Monodromy.PL.Bar.Path
