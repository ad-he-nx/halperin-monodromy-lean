module

public import ArbitraryMonodromy.DescendDiameter

@[expose] public section

/-! One barycentric subdivision shrinks vertex diameters by n/(n+1).
The auxiliary condition P records the bounds from every earlier cone. -/

noncomputable section
namespace Monodromy.Singular.Subdivision
open Convexity LocalSystems.SimplexData Finset
universe u v
variable {k : Type u} [Field k] {n m l : ℕ} {r : ℝ} {a b : Delta m} {v : Vert (Delta m) n}

def Stable (P : Delta m → Prop) : Prop :=
  ∀ (n : ℕ) (v : Vert (Delta m) n), (∀ i, P (v i)) → P (bar m n v)

lemma Stable.near {P : Delta m → Prop} (hp : Stable P) (a : Delta m) (r : ℝ) :
    Stable (fun b => P b ∧ Close a b r) := by
  intro n v hv
  exact ⟨hp n v (fun i => (hv i).1),
    (Close.affine_left (fun i => (hv i).2.symm) (centre n)).symm⟩

lemma cons_thin (hr : 0 ≤ r) (ha : ∀ i, Close a (v i) r) (hv : Thin v r) :
    Thin (Fin.cons a v) r := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Fin.cons_zero] using Close.refl a hr
  · simpa only [Fin.cons_zero,Fin.cons_succ] using ha j
  · simpa only [Fin.cons_zero,Fin.cons_succ] using (ha i).symm
  · simpa only [Fin.cons_succ] using hv i j

theorem shrink (hr : 0 ≤ r) (f : Co k (Delta m) n) (v : Vert (Delta m) n)
    (hv : Thin v r) {P : Delta m → Prop} (hp : Stable P) (hvP : ∀ i, P (v i))
    (hf : ∀ w : Vert (Delta m) n, (∀ i, P (w i)) → Thin w (ratio n * r) → f w = 0) :
    sub (bar m) n f v = 0 := by
  induction n generalizing P with
  | zero =>
    apply hf v hvP
    intro i j
    rw [show j = i by omega]
    exact Close.refl _ (mul_nonneg (ratio_nonneg _) hr)
  | succ n ih =>
    rw [sub_succ,δ_apply]
    apply sum_eq_zero
    intro i _
    apply smul_eq_zero_of_right
    apply ih (cone (bar m (n+1) v) f) (face v i)
      (fun a b => hv _ _) (hp.near (bar m _ v) (ratio (n+1) * r))
      (fun j => ⟨hvP _,hv.bar_close _⟩)
    intro w hw ht
    rw [cone_apply]
    apply hf
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [Fin.cons_zero] using hp _ v hvP
      · simpa only [Fin.cons_succ] using (hw j).1
    · apply cons_thin (mul_nonneg (ratio_nonneg _) hr) (fun j => (hw j).2)
      intro a b t
      exact (ht a b t).trans (mul_le_mul_of_nonneg_right (ratio_step n) hr)

lemma sub_vanish (hr : 0 ≤ r) (f : Co k (Delta m) n)
    (hf : ∀ w : Vert (Delta m) n, Thin w (ratio n * r) → f w = 0)
    (v : Vert (Delta m) n) (hv : Thin v r) : sub (bar m) n f v = 0 :=
  shrink hr f v hv (P := fun _ => True) (fun _ _ _ => trivial)
    (fun _ => trivial) (fun w _ => hf w)

end Monodromy.Singular.Subdivision
