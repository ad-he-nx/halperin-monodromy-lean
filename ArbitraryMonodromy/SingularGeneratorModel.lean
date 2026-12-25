module

public import ArbitraryMonodromy.SingularGeneratorLimit

@[expose] public section

/-! The free tower realizes a simply connected algebra by a minimal
differential algebra, with an explicit quasi-isomorphism to the target. -/

noncomputable section
namespace Monodromy.PL.DGA.Minimal
variable {k : Type} [Field k] (B : DGA k) {i j l n m : ℕ}

def put (n i : ℕ) : (model B n).obj i →ₗ[k] diagonal B i :=
  (LinearEquiv.ofBijective _ (view_bij B (le_max_left i n))).symm.toLinearMap.comp
    ((between B (le_max_right i n)).map i)

lemma view_put (hi : i ≤ m) (hn : n ≤ m) (x : (model B n).obj i) :
    view B hi (put B n i x) = (between B hn).map i x := by
  have he : view B (le_max_left i n) (put B n i x) =
      (between B (le_max_right i n)).map i x :=
    (LinearEquiv.ofBijective _ (view_bij B (le_max_left i n))).apply_symm_apply _
  have g := max_le hi hn
  rw [← view_between B (le_max_left i n) g,he,between_comp]

def inclusion (n : ℕ) : (model B n).Hom (limit B) where
  map := put B n
  map_d i x := by
    apply view_inj B (le_max_left (i+1) n)
    change view B _ (put B n (i+1) ((model B n).d i x)) =
      view B _ (D B i (put B n i x))
    rw [view_put B _ (le_max_right _ _),view_D,view_put B _ (le_max_right _ _),Hom.map_d]
  map_unit := by
    apply view_inj B (Nat.zero_le n)
    change view B _ (put B n 0 (model B n).unit) = view B _ (model B 0).unit
    rw [view_put B _ (le_refl n),Hom.map_unit,view_unit]
  map_mul i j l e x y := by
    apply view_inj B (le_max_left l n)
    change view B _ (put B n l ((model B n).mul i j l e x y)) =
      view B _ (times B i j l e (put B n i x) (put B n j y))
    rw [view_put B _ (le_max_right _ _),view_times,
      view_put B _ (le_max_right _ _),view_put B _ (le_max_right _ _),Hom.map_mul]

lemma view_inclusion (hi : i ≤ m) (hn : n ≤ m) (x : (model B n).obj i) :
    view B hi ((inclusion B n).map i x) = (between B hn).map i x := view_put B hi hn x

lemma inclusion_inj (n i : ℕ) : Function.Injective ((inclusion B n).map i) := by
  intro x y he
  apply between_inj B (le_max_right i n) i
  rw [← view_inclusion B (le_max_left i n),← view_inclusion B (le_max_left i n),he]

lemma inclusion_bij (hi : i ≤ n+1) : Function.Bijective ((inclusion B n).map i) := by
  refine ⟨inclusion_inj B n i,fun x => ?_⟩
  obtain ⟨y,hy⟩ := (between_bij B (le_max_right i n) hi).2 (view B (le_max_left i n) x)
  exact ⟨y,view_inj B (le_max_left i n) ((view_inclusion B _ (le_max_right i n) y).trans hy)⟩

lemma inclusion_edge (n i : ℕ) (x : (model B n).obj i) :
    (inclusion B (n+1)).map i ((edge B n).map i x) = (inclusion B n).map i x := by
  apply view_inj B (le_max_left i (n+1))
  have h := le_max_right i (n+1)
  have he : (edge B n).map i x = (between B (Nat.le_succ n)).map i x := by
    rw [between_step B (le_refl n),between_self]
  erw [view_inclusion B _ h,view_inclusion B _ ((Nat.le_succ n).trans h),he,between_comp]

lemma projection_inclusion (n i : ℕ) (x : (model B n).obj i) :
    (projection B).map i ((inclusion B n).map i x) = (compare B n).map i x := by
  change (compare B i).map i (put B n i x) = _
  rw [← between_compare B (le_max_left i n)]
  change (compare B (max i n)).map i (view B _ (put B n i x)) = _
  rw [view_put B _ (le_max_right i n),between_compare]

lemma projection_inclusion_H (n i : ℕ) (x : (model B n).H i) :
    (projection B).mapH i ((inclusion B n).mapH i x) = (compare B n).mapH i x := by
  obtain ⟨z,rfl⟩ := (model B n).onto i x
  exact congrArg (B.toH i) (Subtype.ext (projection_inclusion B n i z.val))

theorem quasiIso (h : B.SimplyConnected) : (projection B).QuasiIso := by
  intro i
  have hs : Function.Surjective ((inclusion B i).mapH i) :=
    (inclusion B i).mapH_surj (inclusion_bij B (by omega)).2 (inclusion_inj B _ _)
  have hb := (through B h i).1 i (by omega)
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    rw [projection_inclusion_H,projection_inclusion_H] at he
    exact congrArg _ (hb.1 he)
  · intro x
    obtain ⟨a,rfl⟩ := hb.2 x
    exact ⟨_,projection_inclusion_H B i i a⟩

theorem limit_reduced : (limit B).Reduced where
  degreeZero x := by
    obtain ⟨a,rfl⟩ := (inclusion_bij B (n := 0) (i := 0) (by omega)).2 x
    obtain ⟨c,rfl⟩ := (reduced B 0).degreeZero a
    exact ⟨c,by rw [map_smul,Hom.map_unit]⟩
  degreeOne x := by
    obtain ⟨a,rfl⟩ := (inclusion_bij B (n := 0) (i := 1) (by omega)).2 x
    rw [(reduced B 0).degreeOne a,map_zero]

theorem limit_minimal : (limit B).MinimalDifferential where
  degree_one := ⟨fun x y =>
    ((limit_reduced B).degreeOne x).trans ((limit_reduced B).degreeOne y).symm⟩
  decomposes i hi x := by
    obtain ⟨a,rfl⟩ := (inclusion_bij B (n := i) (i := i) (by omega)).2 x
    rw [← Hom.map_d]
    exact (inclusion B i).map_decomposable ((minimal B i).decomposes _ hi a)

end Monodromy.PL.DGA.Minimal
