module

public import ArbitraryMonodromy.Automorphisms

@[expose] public section

/-!
The identities preserved when specializing the defect and each fixed
automorphism. Neither a finite generating set nor a simultaneous model
of the monodromy group is needed.
-/

noncomputable section
namespace Monodromy.Transfer
open Module Filter
universe u v w z a b
variable {k : Type u} [Field k] {ι : Type v} {l : Filter ι}
    {L : ι → Type w} [∀ i, Field (L i)] {S : Scalars k l L}
    {A : Type a} [CommRing A] [Algebra k A]
    {B : ι → Type b} [∀ i, CommRing (B i)] [∀ i, Algebra (L i) (B i)]
    {β : Type z} [Fintype β]

variable {V : ℤ → Submodule k A} {W : ∀ i, ℤ → Submodule (L i) (B i)}
    {δ : β → ℤ}
local notation "End₀" => A →ₗ[k] A
local notation "Bil₀" => A →ₗ[k] A →ₗ[k] A

namespace Frame
variable (M : Frame S A B β)

lemma lin_inverse {f g : End₀} (eq : f.comp g = LinearMap.id) :
    ∀ᶠ i in l, (M.lin i f).comp (M.lin i g) = LinearMap.id := by
  apply M.eq_lin
  intro x
  filter_upwards [M.lin_red g x, M.lin_red f (g x)] with i hg hf
  have H : f (g x) = x := DFunLike.congr_fun eq x
  rw [LinearMap.comp_apply, hg, hf, H, LinearMap.id_apply]

lemma bil_add (a b : Bil₀) :
    ∀ᶠ i in l, M.bil i (a + b) = M.bil i a + M.bil i b := by
  apply M.eq_bil
  intro x y
  filter_upwards [M.bil_red (a+b) x y, M.bil_red a x y, M.bil_red b x y,
    M.red_add (a x y) (b x y)] with i e ha hb h
  simp only [e, LinearMap.add_apply, ha, hb, h]

lemma bil_smul (c : k) (a : Bil₀) :
    ∀ᶠ i in l, M.bil i (c • a) = S.send i c • M.bil i a := by
  apply M.eq_bil
  intro x y
  filter_upwards [M.bil_red (c • a) x y, M.bil_red a x y,
    M.red_smul c (a x y)] with i e ha h
  simp only [e, LinearMap.smul_apply, ha, h]

lemma bil_conj (g h : End₀) (a : Bil₀) :
    ∀ᶠ i in l, M.bil i (conjugate g h a) =
      conjugate (M.lin i g) (M.lin i h) (M.bil i a) := by
  apply M.eq_bil
  intro x y
  filter_upwards [M.bil_red (conjugate g h a) x y, M.lin_red h x, M.lin_red h y,
    M.bil_red a (h x) (h y), M.lin_red g (a (h x) (h y))] with i e ex ey ea eg
  rw [e, conjugate_apply, conjugate_apply, ex, ey, ea, eg]

end Frame

namespace Compatible
variable {M : Frame S A B β} (C : Compatible M δ V W)
include C

lemma bil_defect (f : End₀) :
    ∀ᶠ i in l, M.bil i (defect f) = defect (M.lin i f) := by
  apply M.eq_bil
  intro x y
  filter_upwards [M.bil_red (defect f) x y, C.mul x y, C.mul (f x) y, C.mul x (f y),
    M.lin_red f x, M.lin_red f y, M.lin_red f (x*y),
    M.red_sub (f (x*y)) (f x * y), M.red_sub (f (x*y) - f x * y) (x * f y)]
    with i h hxy hl hr ex ey ep sub₁ sub₂
  rw [h, defect_apply, defect_apply, sub₂, sub₁, hl, hr, ← hxy, ex, ey, ep]

lemma preserves {g : End₀} (hg : Preserves V g) :
    ∀ᶠ i in l, Preserves (W i) (M.lin i g) := by
  have H : ∀ᶠ i in l, (LinearMap.mul (L i) (B i)).compr₂ (M.lin i g) =
      (LinearMap.mul (L i) (B i)).compl₁₂ (M.lin i g) (M.lin i g) := by
    apply M.eq_bil
    intro x y
    filter_upwards [C.mul x y, C.mul (g x) (g y), M.lin_red g x, M.lin_red g y,
      M.lin_red g (x*y)] with i h h' ex ey e
    change M.lin i g (M.red i x * M.red i y) = M.lin i g (M.red i x) * M.lin i g (M.red i y)
    rw [← h, e, hg.mul, h', ex, ey]
  filter_upwards [H] with i hi
  exact ⟨fun x y => DFunLike.congr_fun (DFunLike.congr_fun hi x) y, C.lin hg.shift i⟩

lemma pair {g h : End₀} (e : InversePair V g h) :
    ∀ᶠ i in l, InversePair (W i) (M.lin i g) (M.lin i h) := by
  filter_upwards [C.preserves e.direct, C.preserves e.reverse, M.lin_inverse e.left,
    M.lin_inverse e.right] with i hg hh e₁ e₂
  exact ⟨hg, hh, e₁, e₂⟩

end Compatible
end Monodromy.Transfer
