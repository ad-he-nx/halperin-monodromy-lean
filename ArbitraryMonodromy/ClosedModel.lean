module

public import ArbitraryMonodromy.ClosedGeometric

@[expose] public section

/-! Every space with even weighted complete-intersection cohomology has a finite pure rational model. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

open Singular Singular.Fib
variable {Y : Type} [TopologicalSpace Y] {R : Type} [CommRing R] [Algebra ℚ R]
    (M : Model ℚ Y R) {L : List (MvPolynomial ι ℚ)}

lemma generators_even (e : GradedIso M.grade (piece (weights w) (Ideal.ofList L)))
    (mn : Minimal (Ideal.ofList L)) (even : ∀ i, Odd i → M.grade i = ⊥) (a : ι) :
    Even (w a) := by
  by_contra h
  have ha : Odd (weights w a) := by
    unfold weights
    exact_mod_cast Nat.not_even_iff_odd.mp h
  let r := Ideal.Quotient.mk (Ideal.ofList L) (X a)
  have hr : r ∈ piece (weights w) (Ideal.ofList L) (weights w a) :=
    mem_piece.mpr ⟨_,isWeightedHomogeneous_X _ _ a,rfl⟩
  have hz : e.alg.symm r ∈ M.grade (weights w a) := (e.mem _ _).mp (by rwa [e.alg.apply_symm_apply])
  rw [even _ ha,Submodule.mem_bot,map_eq_zero_iff _ e.alg.symm.injective] at hz
  have bad := mn (X a) (Ideal.Quotient.eq_zero_iff_mem.mp hz) a
  simp at bad

lemma equations_of_sorted (hw : ∀ a, Even (w a)) (s : Sorted (weights w) 1 L) :
    Equations w L := by
  intro p hp
  by_cases h : p = 0
  · exact ⟨1,by decide,by rw [h];exact isWeightedHomogeneous_zero _ _ _⟩
  have hpos := s.lower p hp
  let d := wt (weights w) p
  have hd : 0 < d := hpos
  have hh : IsWeightedHomogeneous w p d.toNat := integral.mpr (by
    rw [Int.toNat_of_nonneg hd.le]
    exact s.homogeneous p hp)
  have hd' := (parity hw hh).resolve_right h
  obtain ⟨m,hm⟩ := hd'
  exact ⟨d.toNat-1,⟨m-1,by omega⟩,by rwa [show d.toNat-1+1=d.toNat by omega]⟩

/-- A finite pure model, with the absence of linear terms recorded
on its defining ideal. All polynomial variables are closed and even. -/
def HasPureModel (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℕ) (hw : ∀ a, Even (w a))
    (L : List (MvPolynomial ι ℚ)) (B : DGA ℚ) (g : (free hw).Hom B) (b : B.Hom (rationalForms Y)),
      (∀ a, 0 < w a) ∧ Minimal (Ideal.ofList L) ∧ L.length = Fintype.card ι ∧
        Tower (DGA.Hom.id (free hw)) L g ∧ Presents g (Ideal.ofList L) ∧ b.QuasiIso

theorem pure_model (H : WeightedCI M.grade) (even : ∀ i, Odd i → M.grade i = ⊥) :
    HasPureModel Y := by
  obtain ⟨ι,fi,v,I,L,P,size,⟨e⟩⟩ := H.minimize
  let w := fun a => (v a).toNat
  have he : v = weights w := funext fun a => (Int.toNat_of_nonneg (P.positive a).le).symm
  have pos : ∀ a, 0 < w a := fun a => by unfold w; have := P.positive a; omega
  have eq := P.ideal
  have mn : Minimal (Ideal.ofList L) := by rw [eq]; exact P.minimal
  have e' : GradedIso M.grade (piece (weights w) (Ideal.ofList L)) := by
    rw [← he,eq]
    exact e
  have hw := generators_even M e' mn even
  have s : Sorted (weights w) 1 L := by rw [← he]; exact P.sorted
  obtain ⟨B,g,b,T,hg,hb,_⟩ :=
    geometric M e' hw pos (equations_of_sorted hw s) (RegularTail.of_weak P.regular)
  exact ⟨ι,fi,w,hw,L,B,g,b,pos,mn,size,T,hg,hb⟩

end Monodromy.PL.Closed

