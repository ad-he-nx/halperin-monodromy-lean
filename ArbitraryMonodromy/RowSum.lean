module

public import ArbitraryMonodromy.SecondPage

@[expose] public section

/-! Reconstruction and projection of the finite sum of all fibre rows. -/

noncomputable section
namespace Monodromy.Coefficients
open CategoryTheory Module TensorProduct Pages
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} (p : Projectors P) (M : Rep.{u} k G)

lemma out_sum : ∑ i ∈ p.degrees, out p M i = 𝟙 (total P M) := by
  apply arrow_ext
  intro x
  change M ⊗[k] A at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m x =>
    rw [hom_sum_apply]
    calc
      _ = ∑ i ∈ p.degrees, m ⊗ₜ[k] p.proj i x := Finset.sum_congr rfl fun _ _ => rfl
      _ = m ⊗ₜ[k] x := by rw [← TensorProduct.tmul_sum, p.sum]
      _ = _ := rfl

lemma out_other (i j : ℤ) (ne : i ≠ j) : out p M i ≫ out p M j = 0 := by
  apply arrow_ext
  intro x
  change M ⊗[k] A at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul m x =>
    change m ⊗ₜ[k] p.proj j (p.proj i x) = 0
    rw [p.on_grade _ _ _ (p.mem i x), ite_eq_right ne, tmul_zero]

namespace SecondPage
variable {p} {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    (B : SecondPage p E) (h : Previous E n)

lemma rebuild (a : ℤ) (x : Col P B.H a M) :
    ∑ i ∈ p.degrees, B.encode h M a i (B.decode h M a i x) = x := by
  have := B.additive a
  simp only [B.encode_decode]
  rw [← LinearMap.sum_apply, ← ModuleCat.hom_sum, ← (B.H a).map_sum, out_sum, (B.H a).map_id]
  rfl

lemma same (a i : ℤ) (x : term E n M a i) :
    ((B.H a).map (out p M i)).hom (B.encode h M a i x) = B.encode h M a i x := by
  rw [← B.encode_decode h M a i, B.decode_encode]

lemma other (a i j : ℤ) (ne : i ≠ j) (x : term E n M a i) :
    ((B.H a).map (out p M j)).hom (B.encode h M a i x) = 0 := by
  have := B.additive a
  rw [← B.same M h a i x, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← (B.H a).map_comp,
    out_other _ _ _ _ ne, (B.H a).map_zero]
  rfl

lemma read_other (a i j : ℤ) (ne : i ≠ j) (x : term E n M a i) :
    B.decode h M a j (B.encode h M a i x) = 0 := by
  apply B.inj
  rw [map_zero, B.encode_decode, B.other M h _ _ _ ne]

include B h in
lemma missing (a i : ℤ) (hi : i ∉ p.degrees) (x : term E n M a i) : x = 0 := by
  apply B.inj h
  rw [map_zero, ← B.rebuild M h a (B.encode h M a i x)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [B.read_other M h a i j (fun e => hi (e.symm ▸ hj)), map_zero]

end SecondPage
end Monodromy.Coefficients
