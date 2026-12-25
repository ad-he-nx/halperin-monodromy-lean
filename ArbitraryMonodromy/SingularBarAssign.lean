module

public import ArbitraryMonodromy.SingularBarBase

@[expose] public section

/-! The path algebra as a graded coproduct. Prescribe the values
on the base and the fibre independently. The triangular formula
for the base generators lets one solve for every disk generator x. -/

noncomputable section
namespace Monodromy.PL.Bar.Path
open DGA.Minimal

variable (B : DGA ℚ) (hb : B.unit ≠ 0) {n m i j l : ℕ} {T : DGA ℚ}

abbrev fibre := Disk.fibre (W B)
abbrev sectionMap := Disk.sectionMap (W B)

variable (f : (limit B).GradedHom T) (g : (fibre B).GradedHom T)

def shifted (i : ℕ) : W B i →ₗ[ℚ] T.obj (i+1) :=
  (g.map _).comp (Disk.generator (W B) i)

def solve (p : (total B).GradedHom T) (i : ℕ) : W B i →ₗ[ℚ] T.obj (i+2) :=
  (f.map _).comp (generator B i) - (p.map _).comp (correction B hb i)

def approx : ℕ → (total B).GradedHom T
  | 0 => Disk.graded (W B) T (shifted B g) (fun _ => 0)
  | n+1 => Disk.graded (W B) T (shifted B g) (solve B hb f (approx n))

lemma approx_y (m : ℕ) (v : W B i) :
    (approx B hb f g m).map _ (Disk.y (W B) i v) = shifted B g i v := by
  cases m <;> rw [approx,Disk.graded_y]

lemma approx_x (m : ℕ) (v : W B i) :
    (approx B hb f g (m+1)).map _ (Disk.x (W B) i v) =
      f.map _ (generator B i v) - (approx B hb f g m).map _ (correction B hb i v) := by
  rw [approx,Disk.graded_x]
  rfl

lemma approx_step {a : (total B).obj i} (ha : a ∈ Disk.below (W B) n i) :
    (approx B hb f g (n+1)).map _ a = (approx B hb f g n).map _ a := by
  induction n generalizing i with
  | zero =>
    exact Disk.agree _ _ _ (fun j hj _ => by omega) (fun j hj _ => by omega) ha
  | succ n ih =>
    refine Disk.agree _ _ _ ?_ ?_ ha
    · intro j hj v
      rw [approx_y,approx_y]
    · intro j hj v
      rw [approx_x,approx_x,ih (Disk.below_mono _ (by omega : j ≤ n) (correction_low B hb v))]

lemma stable (e : n ≤ m) {a : (total B).obj i} (ha : a ∈ Disk.below (W B) n i) :
    (approx B hb f g m).map _ a = (approx B hb f g n).map _ a := by
  induction m,e using Nat.le_induction with
  | base => rfl
  | succ m e ih => exact (approx_step B hb f g (Disk.below_mono _ e ha)).trans ih

def assign : (total B).GradedHom T :=
  Disk.graded (W B) T (shifted B g) (fun i => solve B hb f (approx B hb f g i) i)

lemma assign_y (v : W B i) :
    (assign B hb f g).map _ (Disk.y (W B) i v) = shifted B g i v := rfl

lemma assign_x (v : W B i) :
    (assign B hb f g).map _ (Disk.x (W B) i v) =
      f.map _ (generator B i v) - (approx B hb f g i).map _ (correction B hb i v) := by
  rw [assign,Disk.graded_x]
  rfl

lemma assign_low {a : (total B).obj i} (ha : a ∈ Disk.below (W B) n i) :
    (assign B hb f g).map _ a = (approx B hb f g n).map _ a := by
  refine Disk.agree _ _ _ ?_ ?_ ha
  · intro j hj v
    rw [assign_y,approx_y]
  · intro j hj v
    cases n with
    | zero => omega
    | succ n =>
      rw [assign_x,approx_x,stable B hb f g (by omega : j ≤ n) (correction_low B hb v)]

theorem assign_base (a : (limit B).obj i) :
    (assign B hb f g).map i ((base B hb).map i a) = f.map i a := by
  apply base_ext B ((assign B hb f g).comp (base B hb).graded) f _ i a
  intro j v
  change (assign B hb f g).map _ ((base B hb).map _ _) = _
  rw [base_gen,map_add,assign_x,assign_low B hb f g (correction_low B hb v),sub_add_cancel]

theorem assign_section (a : (fibre B).obj i) :
    (assign B hb f g).map i ((sectionMap B).map i a) = g.map i a :=
  (Disk.free (W B)).ext (f := (assign B hb f g).comp (sectionMap B)) (g := g)
    (fun _ _ => rfl) i a

theorem unique (p q : (total B).GradedHom T)
    (hp : ∀ i x, p.map i ((base B hb).map i x) = q.map i ((base B hb).map i x))
    (hq : ∀ i y, p.map i ((sectionMap B).map i y) = q.map i ((sectionMap B).map i y))
    (i : ℕ) (a : (total B).obj i) : p.map i a = q.map i a := by
  have hy (j : ℕ) (v : W B j) : p.map _ (Disk.y (W B) j v) = q.map _ (Disk.y (W B) j v) :=
    hq _ (Disk.generator (W B) j v)
  apply Disk.graded_ext (W B) p q hy _ i a
  intro j v
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have he := hp _ (generator B j v)
    rw [base_gen,map_add,map_add,Disk.agree _ p q (fun k _ => hy k) ih
      (correction_low B hb v)] at he
    exact add_right_cancel he

end Monodromy.PL.Bar.Path
