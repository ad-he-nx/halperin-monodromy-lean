module

public import ArbitraryMonodromy.SingularHistory
public import ArbitraryMonodromy.SingularStationary

@[expose] public section

/-! Appending a path to the free end of a bridge. The amount of time
allocated to the new segment shrinks to zero with its length parameter.
This gives the stationary lifting property for each projection. -/

noncomputable section
namespace Monodromy.Singular.MappingTorus.Bridge
open scoped unitInterval
universe u
variable {Z A : Type u} [TopologicalSpace Z] [TopologicalSpace A] (f : C(Z,Z))

private def clip : C(ℝ,I) := ⟨Set.projIcc 0 1 zero_le_one,continuous_projIcc⟩

private lemma clip_coe (t : I) : clip t.val = t :=
  Set.projIcc_of_mem zero_le_one t.property

section Append
variable (e : C(A,Bridge f)) (d : C(A,I)) (r : C(I × A,Z))
   (he : ∀ a, q f (e a) = r (d a,a))

private lemma pos (a : A) : 0 < 2 - (d a).val := by linarith [(d a).property.2]

private def front : C(A × I,Z) where
  toFun x := arc f (e x.1) (clip (2*x.2.val/(2-(d x.1).val)))
  continuous_toFun := by
    have := fun x : A × I => (pos d x.1).ne'
    fun_prop

private def back : C(A × I,Z) where
  toFun x := r (clip (2-2*x.2.val),x.1)
  continuous_toFun := by fun_prop

private def append (he : ∀ a, q f (e a) = r (d a,a)) : C(A × I,Z) where
  toFun x := if 2*x.2.val ≤ 2-(d x.1).val then front f e d x else back r x
  continuous_toFun := by
    apply Continuous.if_le (front f e d).continuous (back r).continuous
      (by fun_prop) (by fun_prop)
    rintro ⟨a,t⟩ ht
    dsimp only at ht
    change arc _ _ (clip (2*t.val/(2-(d a).val))) = r (clip (2-2*t.val),a)
    rw [ht,div_self (pos d a).ne',sub_sub_cancel,clip_coe]
    exact (congrArg (arc f (e a)) (clip_coe 1)).trans (he a)

include he in
private lemma append_zero (a : A) : append f e d r he (a,0) = f (p f (e a)) := by
  dsimp [append]
  rw [ite_eq_left (by linarith [pos d a])]
  change arc _ _ (clip (2*0/(2-(d a).val))) = _
  rw [mul_zero,zero_div]
  exact (congrArg (arc f (e a)) (clip_coe 0)).trans (arc_source f (e a))

include he in
private lemma append_static (a : A) (ha : d a = 0) (t : I) :
    append f e d r he (a,t) = arc f (e a) t := by
  dsimp [append]
  rw [ha,ite_eq_left (by simpa using t.property.2)]
  change arc _ _ (clip (2*t.val/(2-(d a).val))) = _
  rw [ha]
  simp [clip_coe]

include he in
private lemma append_one (a : A) : append f e d r he (a,1) = r (0,a) := by
  by_cases ha : d a = 0
  · rw [append_static f e d r he a ha,arc_target,he,ha]
  dsimp [append]
  have h : 0 < (d a).val :=
    lt_of_le_of_ne (d a).property.1 (fun h => ha (Subtype.ext h.symm))
  rw [ite_eq_right (by linarith)]
  change r (clip (2-2*1),a) = _
  rw [mul_one,sub_self]
  exact congrArg (fun t => r (t,a)) (clip_coe 0)

end Append

theorem stationary_q : Stationary (q f) := by
  intro A _ e d r he
  let t : C(A,Bridge f) :=
    ⟨fun a => ⟨(p f (e a),(append f e d r he).curry a),append_zero f e d r he a⟩,
      by fun_prop⟩
  exact ⟨t,append_one f e d r he,fun a ha => ext f rfl (append_static f e d r he a ha)⟩

def reverse (b : Bridge f) : C(I,Z) :=
  (arc f b).comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩

@[fun_prop]
lemma continuous_reverse : Continuous (reverse f) := by
  let R : C(Bridge f × I,Z) := ⟨fun x => arc f x.1 (unitInterval.symm x.2),by fun_prop⟩
  exact R.curry.continuous

lemma reverse_zero (b : Bridge f) : reverse f b 0 = q f b := by
  change arc f b (unitInterval.symm 0) = _
  rw [unitInterval.symm_zero,arc_target]

lemma reverse_one (b : Bridge f) : reverse f b 1 = f (p f b) := by
  change arc f b (unitInterval.symm 1) = _
  rw [unitInterval.symm_one,arc_source]

def reverseBridge : C(Bridge f,Bridge (ContinuousMap.id Z)) :=
  ⟨fun b => ⟨(q f b,reverse f b),reverse_zero f b⟩,by fun_prop⟩

theorem stationary_p : Stationary (p f) := by
  intro A _ e d r he
  let g := ContinuousMap.id Z
  let a := (reverseBridge f).comp e
  have hp : ∀ x, q g (a x) = f (r (d x,x)) := by
    intro x
    rw [← he]
    exact reverse_one f (e x)
  obtain ⟨b,hb,hb'⟩ := stationary_q g A a d (f.comp r) hp
  let t : C(A,Bridge f) :=
    ⟨fun x => ⟨(r (0,x),reverse g (b x)),(reverse_zero g (b x)).trans (hb x)⟩,
      by fun_prop⟩
  refine ⟨t,fun _ => rfl,?_⟩
  intro x hx
  apply ext f
  · change r (0,x) = _
    rw [he,hx]
  · intro u
    change reverse g (b x) u = _
    rw [hb' x hx]
    change arc f (e x) (unitInterval.symm (unitInterval.symm u)) = _
    rw [unitInterval.symm_symm]

end Monodromy.Singular.MappingTorus.Bridge
