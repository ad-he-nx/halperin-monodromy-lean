module

public import ArbitraryMonodromy.SingularBarContract

@[expose] public section

/-! Projection to the generators of index strictly below n.
The contraction respects this filtration. -/

noncomputable section
namespace Monodromy.PL.Bar.Disk

variable (V : ℕ → ModuleCat.{0} ℚ) {n m i j l : ℕ}

def cut (n : ℕ) : (algebra V).Hom (algebra V) :=
  lift V _ (fun j => if j < n then y V j else 0)

lemma cut_y_lt (hj : j < n) (v : V j) :
    (cut V n).map _ (y V j v) = y V j v := by rw [cut,lift_y,ite_eq_left hj]

lemma cut_y_ge (hj : n ≤ j) (v : V j) :
    (cut V n).map _ (y V j v) = 0 := by rw [cut,lift_y,ite_eq_right (not_lt.mpr hj)]; rfl

lemma cut_x_lt (hj : j < n) (v : V j) :
    (cut V n).map _ (x V j v) = x V j v := by rw [← dy,DGA.Hom.map_d,cut_y_lt V hj]

lemma cut_x_ge (hj : n ≤ j) (v : V j) :
    (cut V n).map _ (x V j v) = 0 := by rw [← dy,DGA.Hom.map_d,cut_y_ge V hj,map_zero]

def below (n : ℕ) : Family (algebra V) :=
  fun i => LinearMap.eqLocus ((cut V n).map i) LinearMap.id

lemma below_y (hj : j < n) (v : V j) : y V j v ∈ below V n (j+1) := cut_y_lt V hj v
lemma below_x (hj : j < n) (v : V j) : x V j v ∈ below V n (j+2) := cut_x_lt V hj v
lemma below_one (n : ℕ) : (algebra V).unit ∈ below V n 0 := (cut V n).map_unit

lemma below_mul (n : ℕ) : Product (below V n) (below V n) (below V n) := by
  intro i j l e a b ha hb
  change (cut V n).map _ a = a at ha
  change (cut V n).map _ b = b at hb
  change (cut V n).map _ _ = _
  rw [DGA.Hom.map_mul,ha,hb,LinearMap.id_apply]

variable {T : DGA ℚ}

lemma agree (f g : (algebra V).GradedHom T)
    (hy : ∀ j, j < n → ∀ v, f.map _ (y V j v) = g.map _ (y V j v))
    (hx : ∀ j, j < n → ∀ v, f.map _ (x V j v) = g.map _ (x V j v))
    {a : (algebra V).obj i} (ha : a ∈ below V n i) : f.map i a = g.map i a := by
  change (cut V n).map _ a = a at ha
  rw [← ha]
  apply graded_ext V (f.comp (cut V n).graded) (g.comp (cut V n).graded) _ _ i a
  · intro j v
    change f.map _ ((cut V n).map _ _) = g.map _ ((cut V n).map _ _)
    rcases lt_or_ge j n with hj|hj
    · rw [cut_y_lt V hj,hy j hj]
    · rw [cut_y_ge V hj,map_zero,map_zero]
  · intro j v
    change f.map _ ((cut V n).map _ _) = g.map _ ((cut V n).map _ _)
    rcases lt_or_ge j n with hj|hj
    · rw [cut_x_lt V hj,hx j hj]
    · rw [cut_x_ge V hj,map_zero,map_zero]

lemma agree_hom (f g : (algebra V).Hom T)
    (hy : ∀ j, j < n → ∀ v, f.map _ (y V j v) = g.map _ (y V j v))
    {a : (algebra V).obj i} (ha : a ∈ below V n i) : f.map i a = g.map i a :=
  agree V f.graded g.graded hy (fun j hj v =>
    (f.map_d _ _).trans ((congrArg (T.d _) (hy j hj v)).trans (g.map_d _ _).symm)) ha

lemma below_mono (hn : n ≤ m) : below V n i ≤ below V m i := by
  intro a ha
  exact agree_hom V (cut V m) (DGA.Hom.id _)
    (fun _ hj v => cut_y_lt V (lt_of_lt_of_le hj hn) v) ha

lemma cut_terms (n : ℕ) (a : (algebra V).obj i) :
    (homotopy V).map i ((cut V n).map i a) ∈ Terms.sub (below V n) (below V n) i := by
  induction i,a using induction V with
  | zero i => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | one =>
    rw [DGA.Hom.map_unit,DGA.Hom.map_unit]
    exact Terms.scalar 1 (Submodule.smul_mem _ _ (below_one V n))
  | first i v =>
    rcases lt_or_ge i n with hi|hi
    · rw [cut_y_lt V hi,H_y]
      exact Terms.term _ (below_y V hi v)
    · rw [cut_y_ge V hi,map_zero]; exact Submodule.zero_mem _
  | second i v =>
    rcases lt_or_ge i n with hi|hi
    · rw [cut_x_lt V hi,H_x]
      exact Submodule.add_mem _ (Terms.term _ (below_x V hi v)) (Terms.form _ (below_y V hi v))
    · rw [cut_x_ge V hi,map_zero]; exact Submodule.zero_mem _
  | add i a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | smul i c a ha => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ha
  | mul i j l e a b ha hb =>
    rw [DGA.Hom.map_mul,DGA.Hom.map_mul]
    exact Terms.product (below_mul V n) (below_mul V n) (below_mul V n) e ha hb

lemma h_below {a : (algebra V).obj (i+1)} (ha : a ∈ below V n (i+1)) :
    h V i a ∈ below V n i := by
  have he := cut_terms V n a
  change (cut V n).map _ a = a at ha
  rw [ha] at he
  exact Terms.integrate he

end Monodromy.PL.Bar.Disk
