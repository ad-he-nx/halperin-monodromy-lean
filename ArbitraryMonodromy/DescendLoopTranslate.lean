module

public import ArbitraryMonodromy.DescendLoopAverage

@[expose] public section

/-! On a based path fibration, pre-concatenation is an endomorphism over
the base. Post-concatenation realizes transport around a based loop. -/

noncomputable section
namespace Monodromy.Singular.LoopOps
open BasedPath CategoryTheory
open scoped unitInterval
variable {X k : Type} [TopologicalSpace X] [Field k] {b : X} {n : ℕ}

def toPath (b : X) : C(O b,Total b) := ⟨fun p => ⟨p.toContinuousMap,p.source⟩,by fun_prop⟩

def append {A : Type} [TopologicalSpace A] (f : C(A,Total b)) (g : C(I × A,X))
    (h : ∀ a, endpoint b (f a) = g (0,a)) : C(I × A,Total b) :=
  ⟨fun p => ⟨(BasedPath.join b f g h).curry p,join_start b f g h p.1 p.2⟩,by fun_prop⟩

lemma append_one {A : Type} [TopologicalSpace A] (f : C(A,Total b)) (g : C(I × A,X))
    (h : ∀ a, endpoint b (f a) = g (0,a)) (a : A) (p q : O b)
    (hp : f a = toPath b p) (hq : ∀ t, g (t,a) = q t) :
    append f g h (1,a) = toPath b (p.trans q) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change BasedPath.join b f g h ((1,a),t) = (p.trans q) t
  simp only [BasedPath.join,ContinuousMap.coe_mk,show ((1 : I):ℝ) = 1 from rfl,one_add_one_eq_two,
    mul_comm (t:ℝ) 2,hp,hq]
  rw [Path.trans_apply]
  split_ifs with hs ht
  · exact congrArg p (Set.projIcc_of_mem zero_le_one _)
  · linarith
  · linarith
  · exact congrArg q (Set.projIcc_of_mem zero_le_one _)

def left (p : O b) : Fib.OverEnd (endpoint b) :=
  let f := ContinuousMap.const (Total b) (toPath b p)
  let g : C(I × Total b,X) := ⟨fun t => t.2.val t.1,by fun_prop⟩
  let h : ∀ a, endpoint b (f a) = g (0,a) := fun a => p.target.trans a.property.symm
  ⟨⟨fun a => append f g h (1,a),by fun_prop⟩,fun a => join_end b f g h 1 a⟩

lemma left_val (p q : O b) : (left p).f (toPath b q) = toPath b (p.trans q) := by
  unfold left
  exact append_one _ _ _ _ _ _ rfl (fun _ => rfl)

def back (k : Type) [Field k] (b : X) (n : ℕ) :
    H k (Fib.fibre (endpoint b) b) n ≃ₗ[k] H k (O b) n :=
  homotopyEquiv (ModuleCat.of k k) (loops b).symm.toHomotopyEquiv n

lemma left_op (p : O b) (z : H k (Fib.fibre (endpoint b) b) n) :
    back k b n (mapH k ((left p).vert b) n z) = mapH k (pre p) n (back k b n z) := by
  let a := (loops b).symm.toContinuousMap
  have he : ((left p).vert b).comp a = a.comp (pre p) :=
    ContinuousMap.ext fun q => Subtype.ext (left_val p q)
  change mapH k a n (mapH _ _ _ z) = mapH k (pre p) n (mapH k a n z)
  simp only [mapH,←LinearMap.comp_apply,←induce_comp,he]

lemma post_transport (p : O b) (z : H k (Fib.fibre (endpoint b) b) n) :
    mapH k (post p) n (back k b n (((disk b).serre.condition k).transport p n z)) =
    back k b n z := by
  let h := (disk b).serre.condition k
  let a := (loops b).symm.toContinuousMap
  let g : C(I × O b,X) := ⟨fun t => p t.1,by fun_prop⟩
  let e : ∀ q, endpoint b (toPath b q) = g (0,q) := fun q => q.target.trans p.source.symm
  let i := Fib.incl (endpoint b) p.toContinuousMap 0 p.source
  let j := Fib.incl (endpoint b) p.toContinuousMap 1 p.target
  have H : (i.comp a).Homotopic ((j.comp a).comp (post p)) := by
    refine ⟨{
      toFun t := ⟨(t.1,append (toPath b) g e t),join_end b _ g e t.1 t.2⟩
      continuous_toFun := by fun_prop
      map_zero_left q := Subtype.ext (Prod.ext rfl (Subtype.ext
        (ContinuousMap.ext (join_zero b _ g e q))))
      map_one_left q := Subtype.ext (Prod.ext rfl (append_one _ g e q q p rfl (fun _ => rfl))) }⟩
  obtain ⟨w,rfl⟩ := (h.line_at p.toContinuousMap 0 p.source n).surjective z
  rw [Fib.Condition.transport_restrict]
  have he := induce_homotopic (ModuleCat.of k k) H n
  rw [induce_comp,induce_comp,induce_comp] at he
  exact (LinearMap.congr_fun he w).symm

end Monodromy.Singular.LoopOps
