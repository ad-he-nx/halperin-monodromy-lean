module

public import ArbitraryMonodromy.ClosedWeights
public import ArbitraryMonodromy.FilteredHirschTest

@[expose] public section

/-! Free odd extensions, and the lift from a pure model to a cochain algebra. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} (f : (free hw).Hom A)

abbrev extension (p : Poly w (n+1)) := DGA.single (image f _ p)
abbrev nextMap (p : Poly w (n+1)) := (extension f p).incl.comp f

/-- Starting at a map from the polynomial algebra, adjoin one odd generator
for each polynomial on the list. Its differential is the image of that polynomial. -/
inductive Tower : ∀ {A : DGA ℚ}, (free hw).Hom A → List S → ∀ {B : DGA ℚ}, (free hw).Hom B → Prop
  | nil {A : DGA ℚ} (f : (free hw).Hom A) : Tower f [] f
  | cons {A B : DGA ℚ} {n : ℕ} (f : (free hw).Hom A) (p : Poly w (n+1)) (hn : Odd n)
      {L : List S} {g : (free hw).Hom B} (tail : Tower (nextMap f p) L g) :
      Tower f (p.val :: L) g

variable {f} {g : (free hw).Hom B} {L : List (MvPolynomial ι ℚ)}

lemma adjoin_map (p : Poly w (n+1)) (a : A.Hom C)
    (h : cls (a.comp f) (n+1) p = 0) :
    ∃ b : (extension f p).adjoin.Hom C,
      ∀ (i : ℕ) (q : Poly w i), cls (b.comp (nextMap f p)) i q = cls (a.comp f) i q := by
  obtain ⟨y,hy⟩ := (C.zero_iff (image (a.comp f) _ p)).mp h
  let t : (extension f p).Test :=
    { T := C
      base := a
      image := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight y
      differential := by
        intro c
        change ℚ at c
        change C.d n ((c:ℚ) • y) = a.map _ ((c:ℚ) • (image f _ p).val)
        rw [map_smul,map_smul,hy]
        rfl }
  exact ⟨t.lift,fun _ _ => rfl⟩

lemma Tower.map (T : Tower f L g) (a : A.Hom C)
    (ha : ∀ i (p : Poly w i), p.val ∈ L → cls (a.comp f) i p = 0) :
    ∃ b : B.Hom C, ∀ i (p : Poly w i), cls (b.comp g) i p = cls (a.comp f) i p := by
  induction T with
  | nil => exact ⟨a,fun _ _ => rfl⟩
  | cons f p _ _ ih =>
    obtain ⟨a',he⟩ := adjoin_map (f := f) p a (ha _ p List.mem_cons_self)
    obtain ⟨b,hb⟩ := ih a' (fun i q h => (he i q).trans (ha i q (List.mem_cons_of_mem _ h)))
    exact ⟨b,fun i q => (hb i q).trans (he i q)⟩

lemma Tower.quasi (T : Tower (DGA.Hom.id (free hw)) L g)
    (hg : Presents g (Ideal.ofList L)) (hf : Presents f (Ideal.ofList L)) :
    ∃ b : B.Hom A, b.QuasiIso ∧
      ∀ i (p : Poly w i), b.mapH i (cls g i p) = cls f i p := by
  obtain ⟨b,hb⟩ := T.map f (fun _ p h => (hf.exact_ideal p).mpr (Ideal.subset_span h))
  have he (i : ℕ) : cls (b.comp g) i = cls f i := LinearMap.ext (hb i)
  refine ⟨b,hg.quasi ⟨fun n => ?_,fun {n} p => ?_⟩,hb⟩
  · rw [he]; exact hf.onto _
  · rw [he]; exact hf.exact_ideal _

end Monodromy.PL.Closed

