module

public import ArbitraryMonodromy.FilteredClosedCounts
public import ArbitraryMonodromy.SingularGeneratorForms

@[expose] public section

/-! A pure presentation determines the dimensions of the generators
in the canonical minimal model, not just the dimensions for some
choice of free resolution. In particular that model terminates,
with finite-dimensional generator spaces. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ
variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {g : (free hw).Hom B} {I : Ideal (MvPolynomial ι ℚ)}
  {L : List (MvPolynomial ι ℚ)}

open Module DGA.Minimal

def Distribution (A : DGA ℚ) (w : ι → ℕ) (ns : List ℕ) : Prop :=
  ∀ i : ℕ, FiniteDimensional ℚ (generators A i).V ∧
    finrank ℚ (generators A i).V = multiplicity w ns (i+2)

lemma Distribution.stops [Fintype ι] {ns : List ℕ} (h : Distribution A w ns) :
    Stops A (max (Finset.univ.sup w) (ns.toFinset.sup id)) := by
  apply (stops_iff _).mpr
  intro i hi
  have := (h i).1
  apply (finrank_zero_iff (R:=ℚ)).mp
  rw [(h i).2,multiplicity_above _ _ (by omega)]

lemma Sizes.distribution [Fintype ι] {ns : List ℕ} (h : Sizes (free hw) ns B)
    (pos : ∀ a, 0 < w a) (u : B.Hom (limit A)) (hu : ∀ i, Function.Bijective (u.map i)) :
    Distribution A w ns := by
  intro i
  have hc := (h.polynomial_count pos (i:=i+2) (by omega)).transport
    (LinearEquiv.ofBijective (u.mapQ _) (u.mapQ_bijective hu (i+2)))
  have := hc.1
  exact ⟨(indecomposables A i).symm.finiteDimensional,
    (indecomposables A i).finrank_eq.trans hc.2⟩

theorem Tower.canonical_counts [Fintype ι] (T : Tower (DGA.Hom.id (free hw)) L g)
    (hg : Presents g (Ideal.ofList L)) (b : B.Hom A) (hb : b.QuasiIso)
    (a : A.SimplyConnected) (pos : ∀ i, 0 < w i) (mn : Monodromy.Minimal (Ideal.ofList L)) :
    ∃ ns, Degrees w L ns ∧ Distribution A w ns := by
  have start := start_minimal hw pos
  have hc := hg.no_closed (T.constants start.reduced.degreeZero)
  have st := T.minimal pos (no_terms mn) start hc
  obtain ⟨ns,hns,hs⟩ := T.sizes pos (no_terms mn) start hc
  obtain ⟨u,hu,_⟩ := T.canonical hg b hb a st.reduced st.minimal
  exact ⟨ns,hns,hs.distribution pos u hu⟩

lemma Degrees.bounds {ns : List ℕ} (h : Degrees w L ns) : ∀ i ∈ ns, Odd i ∧ 1 < i := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact ⟨h.1,h.2.1⟩
    exact ih i hi

variable {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]

namespace HasPureModel

theorem generator_dimensions (h : HasPureModel Y) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℕ) (ns : List ℕ),
      (∀ a, Even (w a) ∧ 0 < w a) ∧ (∀ n ∈ ns, Odd n ∧ 1 < n) ∧
      ns.length = Fintype.card ι ∧ Distribution (rationalForms Y) w ns := by
  obtain ⟨ι,fi,w,hw,L,B,g,b,pos,mn,size,T,hg,hb⟩ := h
  obtain ⟨ns,hns,hs⟩ := T.canonical_counts hg b hb (rational_connected Y) pos mn
  refine ⟨ι,fi,w,ns,fun a => ⟨hw a,pos a⟩,?_,?_,hs⟩
  · exact hns.bounds
  · exact (List.Forall₂.length_eq hns).symm.trans size

theorem finite_generators (h : HasPureModel Y) (i : ℕ) :
    FiniteDimensional ℚ (generators (rationalForms Y) i).V := by
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h.generator_dimensions
  exact (hs i).1

theorem stops (h : HasPureModel Y) : ∃ n, Stops (rationalForms Y) n := by
  obtain ⟨_,_,_,_,_,_,_,hs⟩ := h.generator_dimensions
  exact ⟨_,hs.stops⟩

theorem finite_model (h : HasPureModel Y) :
    ∃ n : ℕ, Stops (rationalForms Y) n ∧
      (compare (rationalForms Y) n).QuasiIso ∧
      ∀ i, FiniteDimensional ℚ (generators (rationalForms Y) i).V := by
  obtain ⟨n,hs⟩ := h.stops
  exact ⟨n,hs,finite_quasiIso _ (rational_connected Y) hs,h.finite_generators⟩

end HasPureModel
end Monodromy.PL.Closed
