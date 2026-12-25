module

public import ArbitraryMonodromy.SingularGeneratorStage

@[expose] public section

/-! Degreewise stabilization of the tower of free extensions. We use
the diagonal of the tower as the underlying graded vector space, and
check the algebra identities by moving to one common stage. -/

noncomputable section
namespace Monodromy.PL.DGA.Minimal
variable {k : Type} [Field k] (B : DGA k) {i j l n m r : ℕ}

def between (h : n ≤ m) : (model B n).Hom (model B m) :=
  Nat.leRecOn (motive := fun m => (model B n).Hom (model B m)) h
    (fun {l} f => (edge B l).comp f) (Hom.id _)

lemma between_self (x : (model B n).obj i) : (between B (le_refl n)).map i x = x := by
  rw [between,Nat.leRecOn_self]
  rfl

lemma between_step (h : n ≤ m) (x : (model B n).obj i) :
    (between B h.step).map i x = (edge B m).map i ((between B h).map i x) := by
  unfold between
  rw [Nat.leRecOn_succ h]
  rfl

lemma between_comp (h : n ≤ m) (g : m ≤ r) (x : (model B n).obj i) :
    (between B g).map i ((between B h).map i x) = (between B (h.trans g)).map i x := by
  induction r,g using Nat.le_induction with
  | base => exact between_self B _
  | succ r g ih => rw [between_step B g,between_step B (h.trans g),ih]

lemma between_compare (h : n ≤ m) (x : (model B n).obj i) :
    (compare B m).map i ((between B h).map i x) = (compare B n).map i x := by
  induction m,h using Nat.le_induction with
  | base => rw [between_self]
  | succ m h ih => rw [between_step B h,compare_edge,ih]

lemma between_inj (h : n ≤ m) (i : ℕ) : Function.Injective ((between B h).map i) := by
  induction m,h using Nat.le_induction with
  | base => intro x y he; rwa [between_self,between_self] at he
  | succ m h ih =>
    intro x y he
    rw [between_step B h,between_step B h] at he
    exact ih (edge_inj B m i he)

lemma between_bij (h : n ≤ m) (hi : i ≤ n+1) :
    Function.Bijective ((between B h).map i) := by
  refine ⟨between_inj B h i,?_⟩
  induction m,h using Nat.le_induction with
  | base => exact fun x => ⟨x,between_self B _⟩
  | succ m h ih =>
    intro x
    obtain ⟨y,rfl⟩ := (edge_bij B (n := m) (i := i) (by omega)).2 x
    obtain ⟨a,rfl⟩ := ih y
    exact ⟨a,between_step B h _⟩

abbrev diagonal (i : ℕ) := (model B i).obj i

def view (h : i ≤ n) : diagonal B i →ₗ[k] (model B n).obj i := (between B h).map i

lemma view_self (x : diagonal B i) : view B (le_refl i) x = x := between_self B x

lemma view_inj (h : i ≤ n) : Function.Injective (view B h) := between_inj B h i

lemma view_bij (h : i ≤ n) : Function.Bijective (view B h) :=
  between_bij B h (by omega)

lemma view_between (h : i ≤ n) (g : n ≤ m) (x : diagonal B i) :
    (between B g).map i (view B h x) = view B (h.trans g) x := between_comp B h g x

def D (i : ℕ) : diagonal B i →ₗ[k] diagonal B (i+1) :=
  ((model B (i+1)).d i).comp (view B (by omega))

def times (i j l : ℕ) (e : i+j=l) :
    diagonal B i →ₗ[k] diagonal B j →ₗ[k] diagonal B l :=
  LinearMap.mk₂ k (fun x y =>
    (model B l).mul i j l e (view B (by omega) x) (view B (by omega) y))
    (fun _ _ _ => by rw [map_add,LinearMap.map_add₂])
    (fun _ _ _ => by rw [map_smul,LinearMap.map_smul₂])
    (fun _ _ _ => by rw [map_add,map_add])
    (fun _ _ _ => by rw [map_smul,map_smul])

lemma view_D (h : i+1 ≤ n) (x : diagonal B i) :
    view B h (D B i x) = (model B n).d i (view B (by omega) x) := by
  change (between B h).map (i+1) ((model B (i+1)).d i (view B (by omega) x)) = _
  rw [Hom.map_d,view_between]

lemma view_times (h : l ≤ n) (e : i+j=l) (x : diagonal B i) (y : diagonal B j) :
    view B h (times B i j l e x y) =
      (model B n).mul i j l e (view B (by omega) x) (view B (by omega) y) := by
  change (between B h).map l
    ((model B l).mul i j l e (view B (by omega) x) (view B (by omega) y)) = _
  rw [Hom.map_mul,view_between,view_between]

lemma view_unit (h : 0 ≤ n) :
    view B h (model B 0).unit = (model B n).unit := (between B h).map_unit

def limit : DGA k where
  obj := diagonal B
  d := D B
  dd i x := by
    apply view_inj B (le_refl _)
    rw [view_D,view_D,DGA.dd,map_zero]
  unit := (model B 0).unit
  closed := by
    apply view_inj B (le_refl _)
    rw [view_D,view_unit,DGA.closed,map_zero]
  mul := times B
  one_mul i x := by
    apply view_inj B (le_refl _)
    rw [view_times,view_unit,DGA.one_mul]
  mul_one i x := by
    apply view_inj B (le_refl _)
    rw [view_times,view_unit,DGA.mul_one]
  comm i j x y := by
    apply view_inj B (le_refl _)
    rw [view_times,map_smul,view_times,DGA.comm]
  assoc i j l x y z := by
    apply view_inj B (le_refl _)
    rw [view_times,view_times,view_times,view_times,DGA.assoc]
  leibniz i j x y := by
    apply view_inj B (le_refl _)
    rw [view_D,view_times,DGA.leibniz,map_add,map_smul,view_times,view_times,view_D,view_D]

def projection : (limit B).Hom B where
  map i := (compare B i).map i
  map_d i x := by
    change (compare B (i+1)).map (i+1)
      ((model B (i+1)).d i ((between B (by omega : i ≤ i+1)).map i x)) = _
    erw [Hom.map_d,between_compare]
    rfl
  map_unit := (compare B 0).map_unit
  map_mul i j l e x y := by
    change (compare B l).map l ((model B l).mul i j l e
      ((between B (by omega : i ≤ l)).map i x) ((between B (by omega : j ≤ l)).map j y)) = _
    erw [Hom.map_mul,between_compare,between_compare]
    rfl

end Monodromy.PL.DGA.Minimal
