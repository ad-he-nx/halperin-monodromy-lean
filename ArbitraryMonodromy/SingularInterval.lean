module

public import ArbitraryMonodromy.SingularOver

@[expose] public section

/-! Composition and homotopy invariance of fibre transport. -/

noncomputable section
namespace Monodromy.Singular.Fib
open scoped unitInterval
universe u v r
variable {k : Type u} [Field k] {E : Type r} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)} {a b c : X}

def firstHalf : C(I,I) where
  toFun t := ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

def secondHalf : C(I,I) where
  toFun t := ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

lemma firstHalf_apply (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (firstHalf t) = p t := by
  rw [← Path.extend_apply _ (firstHalf t).property,Path.extend_trans_of_le_half _ _
      (show (firstHalf t:ℝ) ≤ 1/2 by change (t:ℝ)/2 ≤ 1/2; linarith [t.property.2])]
  rw [show 2 * (firstHalf t : ℝ) = t by change 2 * ((t:ℝ)/2) = _; ring]
  exact p.extend_apply t.property

lemma secondHalf_apply (p : Path a b) (q : Path b c) (t : I) :
    (p.trans q) (secondHalf t) = q t := by
  rw [← Path.extend_apply _ (secondHalf t).property,Path.extend_trans_of_half_le _ _
      (show 1/2 ≤ (secondHalf t:ℝ) by change 1/2 ≤ ((t:ℝ)+1)/2; linarith [t.property.1])]
  rw [show 2 * (secondHalf t : ℝ) - 1 = t by change 2 * (((t:ℝ)+1)/2) - 1 = _; ring]
  exact q.extend_apply t.property

namespace Condition
variable (h : Condition k π) {n : ℕ}

lemma transport_refl (x : H k (fibre π a) n) :
    h.transport (Path.refl a) n x = x := by
  let g := (Path.refl a).toContinuousMap
  obtain ⟨z,rfl⟩ := (h.line_at g 0 (show g 0 = a from rfl) n).2 x
  exact (h.transport_restrict (Path.refl a) z).trans
    (restrict_constant g (ContinuousMap.id I) (a := a) (fun _ => rfl) z).symm

lemma transport_trans (p : Path a b) (q : Path b c) (x : H k (fibre π a) n) :
    h.transport (p.trans q) n x = h.transport q n (h.transport p n x) := by
  let g := (p.trans q).toContinuousMap
  obtain ⟨z,rfl⟩ := (h.line_at g 0 (p.trans q).source n).2 x
  have hp := h.transport_lift g p firstHalf (firstHalf_apply p q) z
  have hq := h.transport_lift g q secondHalf (secondHalf_apply p q) z
  have h₀ : firstHalf 0 = 0 := Subtype.ext (show (0:ℝ)/2 = 0 by norm_num)
  have h₁ : secondHalf 1 = 1 := Subtype.ext (show ((1:ℝ)+1)/2 = 1 by norm_num)
  have hm : firstHalf 1 = secondHalf 0 :=
    Subtype.ext (show (1:ℝ)/2 = (0+1)/2 by norm_num)
  rw [restrict_eq g h₀ _ (p.trans q).source,
    restrict_eq g hm _ ((secondHalf_apply p q 0).trans q.source)] at hp
  rw [restrict_eq g h₁ _ (p.trans q).target] at hq
  rw [hp,hq]
  exact h.transport_restrict (p.trans q) z

def vert (s : I) : C(I,I × I) := ⟨fun t => (s,t),by fun_prop⟩
def horiz (t : I) : C(I,I × I) := ⟨fun s => (s,t),by fun_prop⟩

lemma transport_homotopic {p q : Path a b} (e : p.Homotopic q) (n : ℕ) :
    h.transport p n = h.transport q n := by
  obtain ⟨F⟩ := e
  let g : C(I × I,X) := F.toContinuousMap
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := h.square_at g (0,0) (F.source 0) n x
  have hp := h.transport_lift g p (vert 0) (fun t => F.map_zero_left t) z
  have hq := h.transport_lift g q (vert 1) (fun t => F.map_one_left t) z
  have h₀ := restrict_constant g (horiz 0) F.source z
  have h₁ := restrict_constant g (horiz 1) F.target z
  exact hp.trans (h₁.trans (hq.symm.trans (congrArg (h.transport q n) h₀.symm)))

end Condition
end Monodromy.Singular.Fib
