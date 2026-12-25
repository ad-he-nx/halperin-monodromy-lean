module

public import ArbitraryMonodromy.SingularGeneratorWords
public import ArbitraryMonodromy.SullivanDeletion

@[expose] public section

/-! The integer-graded complex obtained after deleting an initial set
of generators. Remaining indices S are ordered above all removed ones. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
open Sullivan
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

def piece (S : Set ι) : ℤ → ModuleCat.{0} k
  | .ofNat i => ModuleCat.of k (P.part S i)
  | .negSucc _ => ModuleCat.of k (⊥ : Submodule k (A.obj 0))

lemma negative (S : Set ι) (m : ℤ) (hm : m < 0) : Subsingleton (P.piece S m) := by
  cases m with
  | ofNat i => change (i : ℤ) < 0 at hm; omega
  | negSucc i =>
    change Subsingleton (↥(⊥ : Submodule k (A.obj 0)))
    infer_instance

def δ (S : Set ι) : ∀ m : ℤ, P.piece S m →ₗ[k] P.piece S (m+1)
  | .ofNat i => ((P.r S).map (i+1)).rangeRestrict.comp ((A.d i).comp (P.part S i).subtype)
  | .negSucc _ => 0

def complex (hm : A.MinimalDifferential) (S : Set ι) (hs : After t S) :
    Sullivan.Complex.{0,0} k where
  obj := P.piece S
  d m n e := e ▸ P.δ S m
  square i j l e f x := by
    subst j l
    cases i with
    | ofNat i =>
      apply Subtype.ext
      change (P.r S).map (i+2) (A.d (i+1) ((P.r S).map (i+1) (A.d i x.val))) = 0
      rw [P.stable hm hs,A.dd,map_zero]
    | negSucc i =>
      change P.δ S _ (P.δ S _ x) = 0
      rw [(P.negative S _ (by omega)).elim x 0,map_zero,map_zero]

def quotient (S T : Set ι) : ∀ m : ℤ, P.piece S m →ₗ[k] P.piece T m
  | .ofNat i => ((P.r T).map i).rangeRestrict.comp (P.part S i).subtype
  | .negSucc _ => 0

lemma quotient_surj (h : T ⊆ S) (m : ℤ) : Function.Surjective (P.quotient S T m) := by
  intro x
  cases m with
  | ofNat i =>
    change P.part T i at x
    exact ⟨⟨x.val,P.part_mono h i x.property⟩,Subtype.ext (P.mem.mp x.property)⟩
  | negSucc i => exact ⟨0,(P.negative T _ (by omega)).elim _ x⟩

lemma quotient_chain (hm : A.MinimalDifferential) (h : T ⊆ S) (ht : After t T)
    (m : ℤ) (x : P.piece S m) :
    P.quotient S T (m+1) (P.δ S m x) = P.δ T m (P.quotient S T m x) := by
  cases m with
  | ofNat i =>
    apply Subtype.ext
    change (P.r T).map _ ((P.r S).map (i+1) (A.d i x.val)) =
      (P.r T).map _ (A.d i ((P.r T).map i x.val))
    rw [P.r_small h,P.stable hm ht]
  | negSucc i => rw [(P.negative S _ (by omega)).elim x 0,map_zero,map_zero,map_zero,map_zero]

def mult (ha : a ∈ S) (h : T ⊆ S) :
    ∀ m : ℤ, P.piece T m →ₗ[k] P.piece S (m+(t a : ℤ))
  | .ofNat i => ((A.mul (t a) i (i+t a) (by omega) (P.x a)).comp
      (P.part T i).subtype).codRestrict (P.part S (i+t a)) (fun y =>
        P.mul_mem _ (P.mem.mpr (P.keep ha)) (P.part_mono h i y.property))
  | .negSucc _ => 0

lemma mult_val (ha : a ∈ S) (h : T ⊆ S) (x : P.part T i) :
    (P.mult ha h i x).val = A.mul (t a) i (i+t a) (by omega) (P.x a) x.val := rfl

lemma mult_even_inj [CharZero k] (ha : a ∈ S) (he : Even (t a)) (m : ℤ) :
    Function.Injective (P.mult ha (Set.Subset.refl S) m) := by
  cases m with
  | ofNat i =>
    intro x y h
    exact Subtype.ext (P.regular a he (show t a+i=i+t a by omega) (congrArg Subtype.val h))
  | negSucc i => exact fun x y _ => (P.negative S _ (by omega)).elim x y

lemma mult_odd_inj (ha : a ∈ S) (h : T ⊆ S) (ha' : a ∉ T) (m : ℤ) :
    Function.Injective (P.mult ha h m) := by
  cases m with
  | ofNat i =>
    intro x y he
    exact Subtype.ext (P.odd_inj ha' (show t a+i=i+t a by omega) x.property y.property
      (congrArg Subtype.val he))
  | negSucc i => exact fun x y _ => (P.negative T _ (by omega)).elim x y

lemma mult_zero (ha : a ∈ S) (h : T ⊆ S) (m : ℤ) (x : P.piece T m) :
    P.quotient S (S \ {a}) (m+(t a : ℤ)) (P.mult ha h m x) = 0 := by
  cases m with
  | ofNat i =>
    apply Subtype.ext
    change (P.r (S \ {a})).map (i+t a) (A.mul (t a) i (i+t a) (by omega) (P.x a) x.val) = 0
    rw [GradedHom.map_mul,P.discard (show a ∉ S \ {a} by simp),LinearMap.map_zero₂]
  | negSucc i => rw [(P.negative T _ (by omega)).elim x 0,map_zero,map_zero]

lemma mult_exact (ha : a ∈ S) (h : T ⊆ S)
    (lift : ∀ (i : ℕ) (x : A.obj (i+t a)), x ∈ P.part S (i+t a) →
      (P.r (S \ {a})).map (i+t a) x = 0 →
      ∃ y ∈ P.part T i, A.mul (t a) i (i+t a) (by omega) (P.x a) y = x) (m : ℤ) :
    LinearMap.range (P.mult ha h m) = LinearMap.ker (P.quotient S (S \ {a}) (m+(t a : ℤ))) := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact P.mult_zero ha h m y
  intro x hx
  rw [LinearMap.mem_ker] at hx
  cases m with
  | ofNat i =>
    obtain ⟨y,hy,he⟩ := lift i x.val x.property (congrArg Subtype.val hx)
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  | negSucc i =>
    suffices x = 0 from ⟨0,(map_zero _).trans this.symm⟩
    generalize he : (Int.negSucc i + (t a : ℤ)) = n at x hx
    cases n with
    | ofNat n =>
      change Int.negSucc i + (t a : ℤ) = (n : ℤ) at he
      apply Subtype.ext
      exact (P.kernel ha x.property (congrArg Subtype.val hx)).small (by omega)
    | negSucc n => exact (P.negative S _ (by omega)).elim x 0

end Monodromy.PL.DGA.Presentation
