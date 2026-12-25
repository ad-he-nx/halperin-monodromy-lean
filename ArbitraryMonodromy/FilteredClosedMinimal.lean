module

public import ArbitraryMonodromy.FilteredHirschQ
public import ArbitraryMonodromy.FilteredClosedVariables

@[expose] public section

/-! A pure tower over a minimal ideal has decomposable differential.
The presentation by even polynomial classes excludes any generator
of degree one, even if a zero equation had been assigned weight two. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ
variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {g : (free hw).Hom B} {I : Ideal (MvPolynomial ι ℚ)}
  {L : List (MvPolynomial ι ℚ)}

def Constants (A : DGA ℚ) : Prop := ∀ x : A.obj 0, ∃ c : ℚ, x = c • A.unit
def NoClosedOne (A : DGA ℚ) : Prop := ∀ x : A.obj 1, A.d 1 x = 0 → x = 0

def NoTerms (L : List S) : Prop :=
  ∀ p ∈ L, ∀ a, p.coeff (Finsupp.single a 1) = 0

lemma no_terms (h : Monodromy.Minimal (Ideal.ofList L)) : NoTerms L :=
  fun p hp => h p (Ideal.subset_span hp)

lemma Tower.constants (T : Tower f L g) (ha : Constants A) : Constants B := by
  induction T with
  | nil => exact ha
  | cons f p hn _ ih =>
    apply ih
    intro x
    obtain ⟨a,rfl⟩ := DGA.Hirsch.below (image f _ p) hn hn.pos x
    obtain ⟨c,rfl⟩ := ha a
    exact ⟨c,by rw [map_smul,DGA.Hom.map_unit]⟩

lemma Presents.no_closed (h : Presents g I) (hb : Constants B) : NoClosedOne B := by
  intro x hx
  let z : B.Z 1 := ⟨x,hx⟩
  obtain ⟨p,hp⟩ := h.onto 1 (B.toH 1 z)
  have he : p = 0 := Subtype.ext ((parity hw (p:=p.val) (n:=1) p.property).resolve_left (by decide))
  rw [he,map_zero,eq_comm,B.zero_iff] at hp
  obtain ⟨a,ha⟩ := hp
  obtain ⟨c,rfl⟩ := hb a
  rw [map_smul,B.closed,smul_zero] at ha
  exact ha.symm

lemma Tower.no_closed (T : Tower f L g) (hb : NoClosedOne B) : NoClosedOne A := by
  induction T with
  | nil => exact hb
  | cons f p _ _ ih =>
    intro x hx
    apply (extension f p).incl_injective 1
    rw [map_zero]
    apply ih hb
    rw [← DGA.Hom.map_d,hx,map_zero]

lemma first_excluded {z : A.Z (n+1)} (u : A.unit ≠ 0) (r : A.Reduced)
    (hz : z.val ∈ A.decomposable (n+1)) (hn : Odd n)
    (he : NoClosedOne (DGA.single z).adjoin) : 1 < n := by
  by_contra hle
  have hp := hn.pos
  obtain rfl : n = 1 := by omega
  have h : A.decomposable 2 = ⊥ :=
    A.no_products (n:=2) (fun i hi hi' => by
      obtain rfl : i=1 := by omega
      exact ⟨fun x y => (r.degreeOne x).trans (r.degreeOne y).symm⟩) (by decide)
  rw [h,Submodule.mem_bot] at hz
  apply DGA.Hirsch.ε_ne z u
  apply he
  erw [DGA.Hirsch.dε,hz,map_zero]

lemma extend_minimal (G : A.Generators n) (r : A.Reduced) (a : A.MinimalDifferential)
    (hn : 1 < n) (hv : ∀ v, G.δ v ∈ A.decomposable (n+1)) :
    G.adjoin.MinimalDifferential where
  degree_one := ⟨fun x y =>
    ((G.reduced r hn).degreeOne x).trans ((G.reduced r hn).degreeOne y).symm⟩
  decomposes i hi x := by
    induction i,x using G.induction with
    | base i x =>
      rw [← G.incl.map_d]
      exact G.incl.map_decomposable (a.decomposes i hi x)
    | gen v =>
      rw [G.generator_d]
      exact G.incl.map_decomposable (hv v)
    | add i x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ (hx hi) (hy hi)
    | smul i c x hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c (hx hi)
    | mul i j l e x y hx hy =>
      rcases Nat.eq_zero_or_pos i with rfl|ip
      · obtain rfl : l = j := by omega
        obtain ⟨c,rfl⟩ := (G.reduced r hn).degreeZero x
        rw [LinearMap.map_smul₂,G.adjoin.one_mul,map_smul]
        exact Submodule.smul_mem _ _ (hy hi)
      rcases Nat.eq_zero_or_pos j with rfl|jp
      · subst l
        obtain ⟨c,rfl⟩ := (G.reduced r hn).degreeZero y
        erw [map_smul,G.adjoin.mul_one,map_smul]
        exact Submodule.smul_mem _ _ (hx hi)
      subst l
      rw [G.adjoin.leibniz]
      exact Submodule.add_mem _ (Submodule.subset_span
        ⟨i+1,j,by omega,by omega,jp,G.adjoin.d i x,y,rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨i,j+1,by omega,ip,by omega,x,G.adjoin.d j y,rfl⟩))

structure MinimalStage (A : DGA ℚ) : Prop where
  unit : A.unit ≠ 0
  reduced : A.Reduced
  minimal : A.MinimalDifferential

lemma start_minimal (hw : ∀ a, Even (w a)) (pos : ∀ a, 0 < w a) :
    MinimalStage (free hw) where
  unit h := one_ne_zero (show (1:S) = 0 from congrArg
    (fun x : (free hw).obj 0 => (x : Poly w 0).val) h)
  reduced := free_reduced hw pos
  minimal :=
    ⟨⟨fun x y => ((free_reduced hw pos).degreeOne x).trans
      ((free_reduced hw pos).degreeOne y).symm⟩,fun _ _ _ => Submodule.zero_mem _⟩

lemma MinimalStage.step (ha : MinimalStage A) (pos : ∀ a, 0 < w a) (p : Poly w (n+1))
    (h : ∀ a, p.val.coeff (Finsupp.single a 1) = 0) (hn : Odd n)
    (hc : NoClosedOne (extension f p).adjoin) : MinimalStage (extension f p).adjoin := by
  have hz : (image f _ p).val ∈ A.decomposable (n+1) :=
    f.map_decomposable (no_linear hw pos p (by omega) h)
  have hi := first_excluded (z:=image f _ p) ha.unit ha.reduced hz hn hc
  refine ⟨?_,(extension f p).reduced ha.reduced hi,
    extend_minimal _ ha.reduced ha.minimal hi (fun v =>
      Submodule.smul_mem _ (show ℚ from v) hz)⟩
  intro he
  apply ha.unit
  apply (extension f p).incl_injective 0
  rw [DGA.Hom.map_unit,map_zero,he]

lemma Tower.minimal (T : Tower f L g) (pos : ∀ a, 0 < w a)
    (h : NoTerms L) (ha : MinimalStage A) (hc : NoClosedOne B) : MinimalStage B := by
  induction T with
  | nil => exact ha
  | cons f p hn tail ih =>
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
      (ha.step pos p (h _ List.mem_cons_self) hn (tail.no_closed hc)) hc

end Monodromy.PL.Closed
