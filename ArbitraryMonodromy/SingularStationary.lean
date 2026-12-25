module

public import ArbitraryMonodromy.SingularHomotopy

@[expose] public section

/-! A lifting lemma for constructing bi-infinite compatible paths.
An endpoint lift that is stationary for zero elapsed time, together
with a section which is a homotopy inverse, gives path lifts with
both ends prescribed. The spaces of parameters may be arbitrary. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus
open ContinuousMap
open scoped unitInterval
universe u
variable {E Z A : Type u} [TopologicalSpace E] [TopologicalSpace Z] [TopologicalSpace A]

def Stationary (p : C(E,Z)) : Prop :=
  ∀ (A : Type u) [TopologicalSpace A] (e : C(A,E)) (d : C(A,I)) (r : C(I × A,Z)),
    (∀ a, p (e a) = r (d a,a)) →
    ∃ t : C(A,E), (∀ a, p (t a) = r (0,a)) ∧ ∀ a, d a = 0 → t a = e a

namespace Stationary

variable {p : C(E,Z)} (hp : Stationary p) (s : C(Z,E)) (hs : ∀ z, p (s z) = z)
   (h : (ContinuousMap.id E).Homotopic (s.comp p))

include hp hs h in
lemma vertical :
    ∃ V : Homotopy (ContinuousMap.id E) (s.comp p), ∀ t x, p (V (t,x)) = p x := by
  obtain ⟨K⟩ := h
  let L : Homotopy (s.comp p) (s.comp p) :=
    ((Homotopy.refl (s.comp p)).comp K).cast rfl (ContinuousMap.ext (fun x =>
      congrArg s (hs (p x))))
  let d : C(I × E,I) := ⟨fun y => ⟨min (2*y.1.val) (2-2*y.1.val),by
      have hy := y.1.property
      constructor
      · exact le_min (by linarith [hy.1]) (by linarith [hy.2])
      · apply min_le_iff.mpr
        rcases le_total y.1.val (1/2) with h|h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)⟩,by fun_prop⟩
  let r : C(I × (I × E),Z) := ⟨fun y => p (K (y.1,y.2.2)),by fun_prop⟩
  have he : ∀ y, p ((K.trans L.symm).toContinuousMap y) = r (d y,y) := by
    rintro ⟨t,x⟩
    change p ((K.trans L.symm) (t,x)) = p (K (d (t,x),x))
    rw [Homotopy.trans_apply]
    dsimp only
    split
    · congr 3
      apply Subtype.ext
      exact (min_eq_left (by linarith : 2*t.val ≤ 2-2*t.val)).symm
    · rw [Homotopy.symm_apply]
      change p (s (p (K (_,x)))) = _
      rw [hs]
      congr 3
      apply Subtype.ext
      change 1 - (2*t.val-1) = min _ _
      rw [min_eq_right (by linarith : 2-2*t.val ≤ 2*t.val)]
      ring
  obtain ⟨v,hv,hv'⟩ := hp (I × E) _ d r he
  refine ⟨⟨v,fun x => (hv' (0,x) ?_).trans ((K.trans L.symm).apply_zero x),
    fun x => (hv' (1,x) ?_).trans ((K.trans L.symm).apply_one x)⟩,?_⟩
  · apply Subtype.ext
    norm_num [d]
  · apply Subtype.ext
    norm_num [d]
  · intro t x
    exact (hv (t,x)).trans (congrArg p (K.apply_zero x))

def adjust (m : C(I × A,I)) : C(I × A,I) where
  toFun x := ⟨|x.1.val - (m x).val|,abs_nonneg _,abs_le.mpr
    ⟨by linarith [x.1.property.1,(m x).property.2],
     by linarith [x.1.property.2,(m x).property.1]⟩⟩
  continuous_toFun := by fun_prop

def clock (m : C(I × A,I)) : C(I × (I × A),I) where
  toFun x := ⟨max (x.2.1.val-x.1.val) (min (x.2.1.val+x.1.val) (m x.2).val),
    le_max_of_le_right (le_min (add_nonneg x.2.1.property.1 x.1.property.1)
      (m x.2).property.1),
    max_le (by linarith [x.2.1.property.2,x.1.property.1])
      (min_le_of_right_le (m x.2).property.2)⟩
  continuous_toFun := by fun_prop

lemma clock_start (m : C(I × A,I)) (x : I × A) : clock m (0,x) = x.1 := by
  apply Subtype.ext
  simp [clock]

lemma clock_end (m : C(I × A,I)) (x : I × A) : clock m (adjust m x,x) = m x := by
  apply Subtype.ext
  dsimp [clock,adjust]
  rw [min_eq_right (by linarith [neg_le_abs (x.1.val-(m x).val)]),
    max_eq_right (by linarith [le_abs_self (x.1.val-(m x).val)])]

include hp hs h in
theorem lift {a b : C(A,E)} (G : Homotopy (p.comp a) (p.comp b)) :
    ∃ F : Homotopy a b, ∀ x, p (F x) = G x := by
  obtain ⟨V,hV⟩ := hp.vertical s hs h
  let L : Homotopy a (s.comp (p.comp a)) := V.compContinuousMap a
  let R : Homotopy b (s.comp (p.comp b)) := V.compContinuousMap b
  let W := (Homotopy.refl s).comp G
  let e := L.trans (W.trans R.symm)
  let J : Homotopy (ContinuousMap.const A (0:I)) (ContinuousMap.const A (1:I)) :=
    ⟨ContinuousMap.fst,fun _ => rfl,fun _ => rfl⟩
  let m := (Homotopy.refl _).trans (J.trans (Homotopy.refl _))
  have em : ∀ x : I × A, p (e x) = G (m x,x.2) := by
    rintro ⟨t,x⟩
    dsimp only [e,m]
    rw [Homotopy.trans_apply,Homotopy.trans_apply]
    split
    · change p (V (_,a x)) = G (0,x)
      rw [hV,Homotopy.apply_zero]
      rfl
    · rw [Homotopy.trans_apply,Homotopy.trans_apply]
      split
      · exact hs _
      · change p (V (_,b x)) = G (1,x)
        rw [hV,Homotopy.apply_one]
        rfl
  let r : C(I × (I × A),Z) :=
    ⟨fun y => G (clock m.toContinuousMap y,y.2.2),by fun_prop⟩
  have he : ∀ x, p (e.toContinuousMap x) = r (adjust m.toContinuousMap x,x) := by
    intro x
    change p (e x) = G (clock _ (_,x),x.2)
    rw [clock_end]
    exact em x
  obtain ⟨v,hv,hv'⟩ := hp (I × A) _ _ _ he
  refine ⟨⟨v,fun x => (hv' (0,x) ?_).trans (e.apply_zero x),
    fun x => (hv' (1,x) ?_).trans (e.apply_one x)⟩,?_⟩
  · apply Subtype.ext
    simp [adjust]
  · apply Subtype.ext
    simp [adjust]
  · rintro ⟨t,x⟩
    refine (hv (t,x)).trans ?_
    change G (clock _ (0,(t,x)),x) = G (t,x)
    rw [clock_start]

end Stationary
end Monodromy.Singular.MappingTorus
