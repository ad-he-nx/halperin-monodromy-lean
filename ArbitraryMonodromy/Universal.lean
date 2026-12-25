module

public import ArbitraryMonodromy.Pages
public import ArbitraryMonodromy.Splitting

@[expose] public section

/-!
The coefficient argument of §1 on mathlib E₂ spectral sequences. The interface
specifies the products and identifications used on a page. In particular it does
not assume vanishing of the universal differentials or injectivity of cohomology.
-/

noncomputable section
namespace Monodromy
open CategoryTheory

universe u v w z t
variable {k : Type u} [Field k] {C : Type v} {G : Type z} [Group G]

/-- Passing the left inverse through an arbitrary additive coefficient functor.
The additivity is used only to identify the image of the defect. -/
theorem LeibnizData.detect (L : LeibnizData.{u,z,t} k G)
    (H : Rep.{t} k G ⥤ ModuleCat.{w} k) [H.Additive] (split : IsSplitMono L.defect)
    (D : H.obj L.E)
    (rule : (H.map L.post).hom D = (H.map L.left).hom D + (H.map L.right).hom D) :
    D = 0 := by
  have zero : (H.map L.defect).hom D = 0 := by
    rw [LeibnizData.defect, H.map_sub, H.map_sub, ModuleCat.hom_sub, ModuleCat.hom_sub,
      LinearMap.sub_apply, LinearMap.sub_apply, rule, add_sub_cancel_left, sub_self]
  obtain ⟨r⟩ := split.exists_splitMono
  have he := congrArg (fun f => H.map f) r.id
  change H.map (L.defect ≫ r.retraction) = H.map (𝟙 L.E) at he
  rw [H.map_comp, H.map_id] at he
  have hD := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) D
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, zero, map_zero] at hD
  exact hD.symm

namespace Pages

variable (E : Family.{u,v,w} k C) (n : ℕ)

/-- A pairing at three slots together with its two products on differential
targets. In the horizontal case `onRight` includes the Koszul sign. -/
structure Pairing (M N P : C) (a i b j c l : ℤ) where
  prod : term E n M a i →ₗ[k] term E n N b j →ₗ[k] term E n P c l
  onLeft : target E n M a i →ₗ[k] term E n N b j →ₗ[k] target E n P c l
  onRight : term E n M a i →ₗ[k] target E n N b j →ₗ[k] target E n P c l
  leibniz : ∀ x y, d E n P c l (prod x y) =
    onLeft (d E n M a i x) y + onRight x (d E n N b j y)

/-- Data at an odd page identified with E₂.

* `dual i` indexes (Aⁱ)ᵛ and `both i j` the tensor of two such duals.
* `pull` and `pullD` are induced by dual multiplication on coefficients.
* `assemble` and `assemble₂` send tuples of differential targets to coefficient
  cohomology. Compatibility is required for arbitrary tuples.
* `horizontalCoeff M i` indexes M ⊗ Aⁱ. Evaluation incorporates contraction.
-/
structure Universal (L : LeibnizData.{u,z,t} k G) where
  H : Rep.{t} k G ⥤ ModuleCat.{w} k
  additive : H.Additive
  dual : ℤ → C
  both : ℤ → ℤ → C
  u : ∀ i, term E n (dual i) 0 i
  times : ∀ i j, Pairing E n (dual i) (dual j) (both i j) 0 i 0 j 0 (i + j)
  pull : ∀ i j, term E n (dual (i + j)) 0 (i + j) →ₗ[k] term E n (both i j) 0 (i + j)
  pullD : ∀ i j, target E n (dual (i + j)) 0 (i + j) →ₗ[k] target E n (both i j) 0 (i + j)
  natural : ∀ i j x, d E n (both i j) 0 (i + j) (pull i j x) =
    pullD i j (d E n (dual (i + j)) 0 (i + j) x)
  identity : ∀ i j, pull i j (u (i + j)) = (times i j).prod (u i) (u j)
  assemble : (∀ i, target E n (dual i) 0 i) →ₗ[k] H.obj L.E
  faithful : Function.Injective assemble
  assemble₂ : (∀ i j, target E n (both i j) 0 (i + j)) →ₗ[k] H.obj L.B
  post : ∀ z, (H.map L.post).hom (assemble z) = assemble₂ (fun i j => pullD i j (z (i + j)))
  left : ∀ z, (H.map L.left).hom (assemble z) =
    assemble₂ (fun i j => (times i j).onLeft (z i) (u j))
  right : ∀ z, (H.map L.right).hom (assemble z) =
    assemble₂ (fun i j => (times i j).onRight (u i) (z j))
  horizontalCoeff : C → ℤ → C
  evaluate : ∀ M a i, Pairing E n (horizontalCoeff M i) (dual i) M a 0 0 i a i
  recover : ∀ M a i (z : term E n M a i), ∃ x, (evaluate M a i).prod x (u i) = z

variable {E n} {L : LeibnizData.{u,z,t} k G}

namespace Universal

variable (U : Universal E n L)

/-- Differentiating the two descriptions of multiplication. -/
theorem universal_cycles (hs : IsSplitMono L.defect) :
    ∀ i, d E n (U.dual i) 0 i (U.u i) = 0 := by
  let z := fun i => d E n (U.dual i) 0 i (U.u i)
  have := U.additive
  have hz : U.assemble z = 0 := by
    apply L.detect U.H hs
    rw [U.post, U.left, U.right, ← map_add]
    apply congrArg U.assemble₂
    funext i j
    change U.pullD i j (d E n (U.dual (i + j)) 0 (i + j) (U.u (i + j))) = _
    rw [← U.natural, U.identity, (U.times i j).leibniz]
    rfl
  have h : z = 0 := U.faithful (by rwa [map_zero])
  exact fun i => congrFun h i

include U in
/-- Recover any class from the horizontal row, then apply Leibniz again. -/
theorem quiet (support : EvenRows E) (hs : IsSplitMono L.defect) : Quiet E n := by
  intro M a i
  apply DFunLike.ext
  intro y
  obtain ⟨x, rfl⟩ := U.recover M a i y
  rw [(U.evaluate M a i).leibniz, horizontal support, U.universal_cycles hs]
  simp

end Universal

/-- Coefficient data are required only under the inductive identification with E₂.
The quantification over all coefficients in `Quiet` is essential here. -/
def HasPairings (E : Family.{u,v,w} k C) (L : ℤ → LeibnizData.{u,z,t} k G) : Prop :=
  ∀ n : ℕ, Odd (number n) → (∀ m < n, Quiet E m) →
    Nonempty (Universal E n (L (number n - 1)))

/-- The abstract collapse theorem. The output concerns all entries of the actual
page differentials, including entries away from the shape of the complex. -/
theorem collapse (support : EvenRows E) {L : ℤ → LeibnizData.{u,z,t} k G}
    (pairs : HasPairings E L)
    (split : ∀ s, 0 < s → Even s → IsSplitMono (L s).defect) : Collapse E := by
  apply collapse_of_quiet
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Int.even_or_odd (number n) with he | ho
    · exact parity support n he
    · obtain ⟨U⟩ := pairs n ho ih
      apply U.quiet support
      apply split
      · have := ge_two n; omega
      · rw [Int.odd_iff] at ho
        rw [Int.even_iff]; omega

end Pages
end Monodromy
