module

public import ArbitraryMonodromy.SingularGeneratorKill

@[expose] public section

/-! Verification of the word-length filtration for the sequence
obtained by removing an odd generator. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
open Sullivan
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

def filtration (S : Set ι) : ∀ m : ℤ, ℕ → Submodule k (P.piece S m)
  | .ofNat i,j => (A.words i j).comap (P.part S i).subtype
  | .negSucc _,_ => ⊥

lemma filtration_large (d : ℕ) (hd : ∀ a, t a ≤ d) (S : Set ι) (j : ℕ) :
    ∃ N : ℤ, ∀ n ≥ N, P.filtration S n j = ⊤ := by
  refine ⟨↑(j*d)+1,fun n h => ?_⟩
  apply top_unique
  intro x _
  cases n with
  | negSucc i => exact (P.negative S _ (by omega)).elim x 0 ▸ Submodule.zero_mem _
  | ofNat i =>
    change (↑(j*d):ℤ)+1 ≤ (i:ℤ) at h
    exact (Word.high P d hd i x.val j (by omega)).lower (by omega)

lemma filtration_stop (S : Set ι) (n : ℤ) : ∃ j, P.filtration S n j = ⊥ := by
  cases n with
  | negSucc i => exact ⟨0,rfl⟩
  | ofNat i =>
    refine ⟨i+1,bot_unique ?_⟩
    intro x hx
    exact Subtype.ext (Word.stop (show A.Word (i+1) x.val from hx) (by omega))

lemma filtration_d (hm : A.MinimalDifferential) (S : Set ι) (n : ℤ) (j : ℕ) (x : P.piece S n)
    (hx : x ∈ P.filtration S n j) : P.δ S n x ∈ P.filtration S (n+1) (j+1) := by
  cases n with
  | negSucc i =>
    rw [(P.negative S _ (by omega)).elim x 0,map_zero]
    exact Submodule.zero_mem _
  | ofNat i => exact Word.map (P.r S) ((show A.Word j x.val from hx).differential hm)

lemma filtration_quotient (h : T ⊆ S) (n : ℤ) (j : ℕ) :
    (P.filtration S n j).map (P.quotient S T n) = P.filtration T n j := by
  cases n with
  | negSucc i =>
    change Submodule.map _ ⊥ = ⊥
    exact Submodule.map_bot _
  | ofNat i =>
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact Word.map (P.r T) (show A.Word j x.val from hx)
    intro x hx
    exact ⟨⟨x.val,P.part_mono h i x.property⟩,hx,Subtype.ext (P.mem.mp x.property)⟩

lemma filtration_mult (ha : a ∈ S) (h : T ⊆ S) (ha' : a ∉ T)
    (m n : ℤ) (e : m+(t a : ℤ) = n) (j : ℕ) (x : P.piece T m)
    (hx : P.multTo ha h m n e x ∈ P.filtration S n (j+1)) :
    x ∈ P.filtration T m j := by
  subst n
  cases m with
  | negSucc i =>
    rw [(P.negative T _ (by omega)).elim x 0]
    exact Submodule.zero_mem _
  | ofNat i =>
    have e : t a+i=i+t a := by omega
    have H : A.Word (j+1) (A.mul (t a) i (i+t a) e (P.x a) x.val) := hx
    have hy : A.Word j (P.partialAt a e (A.mul (t a) i (i+t a) e (P.x a) x.val)) :=
      H.partialAt P a i e
    have hz := hy.map (P.r T)
    erw [P.read_partial ha',P.mem.mp x.property] at hz
    exact hz

variable (hm : A.MinimalDifferential) (hs : After t S) (d : ℕ) (hd : ∀ a, t a ≤ d)

def length : Words (P.complex hm S hs) where
  F := P.filtration S
  large := P.filtration_large d hd S
  stop := P.filtration_stop S

variable [CharZero k]

include hd in
lemma odd_minimal (ha : a ∈ S) (hmin : ∀ b ∈ S, t a ≤ t b) (ho : Odd (t a)) :
    Sullivan.Minimal (P.oddStep hm hs ha hmin ho) (P.length hm hs d hd)
      (P.length hm (after hs hmin) d hd) where
  differential := P.filtration_d hm S
  quotient := P.filtration_quotient Set.sdiff_subset
  multiplication := P.filtration_mult ha Set.sdiff_subset (by simp)

end Monodromy.PL.DGA.Presentation
