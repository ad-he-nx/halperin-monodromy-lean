module

public import ArbitraryMonodromy.ClosedFree

@[expose] public section

/-! Polynomial presentations of cohomology and the quasi-isomorphism criterion. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable {A B : DGA ℚ} {hw : ∀ a, Even (w a)} (f : (free hw).Hom A) (g : A.Hom B)

def image (n : ℕ) : Poly w n →ₗ[ℚ] A.Z n :=
  (f.map n).codRestrict _ (fun x => by
    change A.d n (f.map n x) = 0
    rw [← f.map_d]
    exact map_zero (f.map _) )

def cls (n : ℕ) : Poly w n →ₗ[ℚ] A.H n := (A.toH n).comp (image f n)

lemma cls_prod (p : Poly w i) (q : Poly w j) :
    cls f (i+j) (product w rfl p q) = A.cup i j (cls f i p) (cls f j q) := by
  change A.toH _ _ = A.cup _ _ (A.toH _ _) (A.toH _ _)
  rw [A.cup_toH]
  exact congrArg _ (Subtype.ext (f.map_mul _ _ _ rfl p q))

lemma cls_unit :
    cls f 0 ⟨1,isWeightedHomogeneous_one ℚ w⟩ = A.toH 0 ⟨A.unit,A.closed⟩ :=
  congrArg (A.toH 0) (Subtype.ext f.map_unit)

lemma cls_comp (p : Poly w n) :
    cls (g.comp f) n p = g.mapH n (cls f n p) := rfl

structure Presents (I : Ideal S) : Prop where
  onto (n : ℕ) : Function.Surjective (cls f n)
  exact_ideal {n : ℕ} (p : Poly w n) : cls f n p = 0 ↔ p.val ∈ I

lemma start (hw : ∀ a, Even (w a)) : Presents (DGA.Hom.id (free hw)) ⊥ where
  onto n x := by
    obtain ⟨z,rfl⟩ := (free hw).onto _ x
    exact ⟨z.val,rfl⟩
  exact_ideal {n} p := by
    let z := image (DGA.Hom.id (free hw)) n p
    have hz : z = 0 ↔ p.val ∈ (⊥ : Ideal S) := by
      rw [Ideal.mem_bot]
      exact ⟨fun h => congrArg (fun x : (free hw).Z n => (x.val : Poly w n).val) h,
        fun h => Subtype.ext (Subtype.ext h)⟩
    change (free hw).toH n z = 0 ↔ _
    rw [← hz,← LinearMap.mem_ker,DGA.kernel]
    cases n with
    | zero => rw [DGA.boundaries,Submodule.mem_bot]
    | succ i =>
      rw [DGA.boundaries,LinearMap.mem_range]
      exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨0,h.symm⟩⟩

variable {f g} {I : Ideal (MvPolynomial ι ℚ)}

lemma Presents.quasi (hA : Presents f I) (hB : Presents (g.comp f) I) :
    g.QuasiIso := by
  intro n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨p,rfl⟩ := hA.onto n x
    exact (hA.exact_ideal p).mpr ((hB.exact_ideal p).mp hx)
  · intro y
    obtain ⟨p,rfl⟩ := hB.onto n y
    exact ⟨cls f n p,rfl⟩

lemma Presents.regular (h : Presents f I) (p : Poly w n) (reg : RegularMod I p.val) (i : ℕ) :
    Function.Injective (A.cup n i (cls f n p)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨q,rfl⟩ := h.onto i x
  rw [← cls_prod] at hx
  exact (h.exact_ideal q).mpr (reg _ ((h.exact_ideal _).mp hx))

end Monodromy.PL.Closed

