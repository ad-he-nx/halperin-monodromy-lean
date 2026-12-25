module

public import ArbitraryMonodromy.SingularDiskSerre

@[expose] public section

/-! The based path fibration. For time t the path lifts by appending
the segment between times zero and t, then rescaling a path of length
1+t to the unit interval. -/

noncomputable section
namespace Monodromy.Singular.BasedPath
open Fib
open scoped unitInterval
universe v
variable {X : Type v} [TopologicalSpace X]

abbrev Total (x : X) := {p : C(I,X) // p 0 = x}

variable (x : X)

def endpoint : C(Total x,X) := ⟨fun p => p.val 1,by fun_prop⟩

def shrink : C((I × Total x) × I,X) where
  toFun p := p.1.2.val (p.1.1 * p.2)
  continuous_toFun := by
    have e : Continuous fun p : (I × Total x) × I => p.1.1 * p.2 := by
      apply Continuous.subtype_mk
      fun_prop
    exact (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).eval e

theorem contractible : ContractibleSpace (Total x) := by
  let c : Total x := ⟨ContinuousMap.const _ x,rfl⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.const _ c) (ContinuousMap.id (Total x)) := {
    toFun p := ⟨(shrink x).curry p,by
      change p.2.val (p.1 * 0) = x
      rw [mul_zero,p.2.property]⟩
    continuous_toFun := by fun_prop
    map_zero_left p := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change p.val (0*t) = x
      rw [zero_mul,p.property]
    map_one_left p := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro t
      change p.val (1*t) = p.val t
      rw [one_mul] }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_,⟨H.symm⟩⟩

def loops : fibre (endpoint x) x ≃ₜ Path x x where
  toFun p := ⟨p.val.val,p.val.property,p.property⟩
  invFun p := ⟨⟨p.toContinuousMap,p.source⟩,p.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Path.continuous_uncurry_iff.mp (by
    change Continuous fun p : fibre (endpoint x) x × I => p.1.val.val p.2
    fun_prop)
  continuous_invFun := by fun_prop

def clip : C(ℝ,I) := ⟨Set.projIcc 0 1 zero_le_one,continuous_projIcc⟩
lemma clip_coe (t : I) : clip (t:ℝ) = t := Set.projIcc_of_mem zero_le_one t.property

section
variable {A : Type} [TopologicalSpace A] (f : C(A,Total x)) (g : C(I × A,X))
    (h : ∀ a, endpoint x (f a) = g (0,a))

def join (h : ∀ a, endpoint x (f a) = g (0,a)) : C((I × A) × I,X) where
  toFun p := if (p.2:ℝ) * (1+p.1.1.val) ≤ 1 then
    (f p.1.2).val (clip (p.2.val * (1+p.1.1.val)))
    else g (clip (p.2.val * (1+p.1.1.val) - 1),p.1.2)
  continuous_toFun := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    rintro ⟨⟨t,a⟩,s⟩ hs
    dsimp only at hs ⊢
    rw [hs,sub_self,show clip 0 = 0 from clip_coe 0,show clip 1 = 1 from clip_coe 1]
    exact h a

include h in
lemma join_start (t : I) (a : A) : join x f g h ((t,a),0) = x := by
  simp [join,show clip 0 = 0 from clip_coe 0,(f a).property]

include h in
lemma join_zero (a : A) (s : I) : join x f g h ((0,a),s) = (f a).val s := by
  simp [join,s.property.2,clip_coe]

include h in
lemma join_end (t : I) (a : A) : join x f g h ((t,a),1) = g (t,a) := by
  by_cases ht : t = 0
  · rw [ht,join_zero]; exact h a
  have ht' : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun e => ht (Subtype.ext e.symm))
  simp [join,show ¬ 1+(t:ℝ) ≤ 1 by linarith,clip_coe]

end

theorem disk : DiskLifting (endpoint x) := by
  intro n f g h
  let F : C(I × Cube n,Total x) :=
    ⟨fun p => ⟨(join x f g h).curry p,join_start x f g h p.1 p.2⟩,by fun_prop⟩
  exact ⟨F,fun a => Subtype.ext (ContinuousMap.ext (join_zero x f g h a)),join_end x f g h⟩

end Monodromy.Singular.BasedPath
