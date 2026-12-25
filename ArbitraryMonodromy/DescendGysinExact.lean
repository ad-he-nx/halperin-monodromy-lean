module

public import ArbitraryMonodromy.DescendGysinCup
public import ArbitraryMonodromy.FilteredGysinBasis

@[expose] public section

/-! Exactness for multiplication by the circle transgression, and
its application to fibrations with sphere cohomology in the total space. -/

noncomputable section
namespace Monodromy.Singular.Fib.Gysin
open LocalSystems CategoryTheory CategoryTheory.Limits Filtered
universe u v
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    (G : Gysin k A π) {q : ℤ}

include G in
theorem third (p q : ℤ) (hq : q = 0 ∨ q = 1) {n : ℕ} (e : p+q = n)
    (ht : Subsingleton (H k Y n)) : Subsingleton ((T k π).E 3 (p,q)) := by
  apply G.rows.third p q hq (bounded k π (scalars k X))
    (abutment k π (scalars k X) (p+q))
  rw [e]
  exact ht

include G in
theorem h1 (ht : Subsingleton (H k Y 1)) : Subsingleton (H k X 1) := by
  have he := G.third 1 0 (.inl rfl) rfl ht
  have hs : Subsingleton ((T k π).E 2 (-1,1)) :=
    ModuleCat.isZero_iff_subsingleton.mp (quadrant π (scalars k X) 2 (-1) 1 (.inl (by decide)))
  have ht' : Subsingleton ((T k π).E 2 (1,0)) :=
    Function.Surjective.subsingleton (G.rows.surj (-1) 1 rfl he)
  exact (G.lower 1).injective.subsingleton

lemma sign_ne (k : Type u) [Field k] (i : ℕ) : Serre.sign k i ≠ 0 := by
  unfold Serre.sign
  split <;> simp

theorem injective (a : ℕ) (ht : Subsingleton (H k Y (a+1))) :
    Function.Injective (fun y : H k X a => cupH y G.euler) := by
  intro y z h
  have hz := G.third a 1 (.inr rfl) (by omega) ht
  have hinj := G.rows.inj a (a+2 : ℕ) (by omega) hz
  apply (G.upper a).injective
  apply hinj
  change (T k π).δ (step a) (G.upper a y) = (T k π).δ (step a) (G.upper a z)
  change cupH y G.euler = cupH z G.euler at h
  rw [G.differential,G.differential,h]

theorem surjective (a : ℕ) (ht : Subsingleton (H k Y (a+2))) :
    Function.Surjective (fun y : H k X a => cupH y G.euler) := by
  intro z
  have hz := G.third (a+2 : ℕ) 0 (.inl rfl) (by omega) ht
  have hsur := G.rows.surj a (a+2 : ℕ) (by omega) hz
  obtain ⟨y,hy⟩ := hsur (Serre.sign k a • G.lower (a+2) z)
  obtain ⟨x,rfl⟩ := (G.upper a).surjective y
  change (T k π).δ (step a) (G.upper a x) = _ at hy
  rw [G.differential] at hy
  exact ⟨x,(G.lower (a+2)).injective ((smul_right_injective _ (sign_ne k a)) hy)⟩

theorem powers [PathConnectedSpace X] (n : ℕ) (hn : 0 < n)
    (total : ∀ i : ℕ, i+1 ≠ 2*n+1 → Subsingleton (H k Y (i+1)))
    (nil : IsNilpotent (single 2 G.euler)) :
    Truncated.PowersOf G.euler (n+1) :=
  Truncated.of_gysin G.euler n hn (G.h1 (total 0 (by omega))) nil
    (fun a ha => G.injective a (total a (by omega)))
    (fun a ha => G.surjective a (total (a+1) ha))

end Monodromy.Singular.Fib.Gysin
