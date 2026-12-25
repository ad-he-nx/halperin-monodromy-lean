module

public import ArbitraryMonodromy.SingularGeneratorComplex

@[expose] public section

/-! The exact sequence of complexes used by the deletion argument. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}

lemma leibniz_to (A : DGA k) (e : i+j=l) (x : A.obj i) (y : A.obj j) :
    A.d l (A.mul i j l e x y) = A.mul (i+1) j (l+1) (by omega) (A.d i x) y +
      (-1:k)^i • A.mul i (j+1) (l+1) (by omega) x (A.d j y) := by
  subst l
  exact A.leibniz i j x y

namespace Presentation
open Sullivan
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

lemma after (hs : After t S) (hmin : ∀ b ∈ S, t a ≤ t b) : After t (S \ {a}) := by
  intro b hb c hc
  by_cases he : b = a
  · subst b
    exact hmin c hc.1
  exact hs b (fun h => hb ⟨h,he⟩) c hc.1

def multTo (ha : a ∈ S) (h : T ⊆ S) (m n : ℤ) (e : m+(t a : ℤ)=n) :
    P.piece T m →ₗ[k] P.piece S n := e ▸ P.mult ha h m

lemma multTo_val (ha : a ∈ S) (h : T ⊆ S) (e : (i:ℤ)+(t a:ℤ)=(j:ℤ))
    (x : P.part T i) :
    (P.multTo ha h i j e x).val = A.mul (t a) i j (by omega) (P.x a) x.val := by
  obtain rfl : j = i+t a := by omega
  rfl

lemma mult_chain (hm : A.MinimalDifferential) (ha : a ∈ S) (hmin : ∀ b ∈ S, t a ≤ t b)
    (h : T ⊆ S)
    (pass : ∀ i j e (y : A.obj i),
      A.mul (t a) i j e (P.x a) ((P.r S).map i y) =
        A.mul (t a) i j e (P.x a) ((P.r T).map i y))
    (m n : ℤ) (e : m+(t a:ℤ)=n) (x : P.piece T m) :
    P.δ S n (P.multTo ha h m n e x) =
      (-1:k)^(t a) • P.multTo ha h (m+1) (n+1) (by omega) (P.δ T m x) := by
  subst n
  cases m with
  | negSucc i =>
    rw [(P.negative T _ (by omega)).elim x 0,map_zero,map_zero,map_zero,map_zero,smul_zero]
  | ofNat i =>
    apply Subtype.ext
    change (P.r S).map (i+t a+1) (A.d (i+t a)
      (A.mul (t a) i (i+t a) (by omega) (P.x a) x.val)) =
      (-1:k)^(t a) • (P.multTo ha h (↑(i+1:ℕ)) (↑(i+t a+1:ℕ)) (by omega)
        (P.δ T i x)).val
    erw [P.multTo_val,A.leibniz_to,map_add,map_smul,GradedHom.map_mul,GradedHom.map_mul,
      P.closed hm hmin,LinearMap.map_zero₂,zero_add,P.keep ha,pass]
    rfl

variable (hm : A.MinimalDifferential) (hs : After t S) (ha : a ∈ S)
    (hmin : ∀ b ∈ S, t a ≤ t b)

def step (h : T ⊆ S) (ht : After t T)
    (inj : ∀ m : ℤ, Function.Injective (P.mult ha h m))
    (lift : ∀ (i : ℕ) (x : A.obj (i+t a)), x ∈ P.part S (i+t a) →
      (P.r (S \ {a})).map (i+t a) x = 0 →
      ∃ y ∈ P.part T i, A.mul (t a) i (i+t a) (by omega) (P.x a) y = x)
    (pass : ∀ i j e (y : A.obj i),
      A.mul (t a) i j e (P.x a) ((P.r S).map i y) =
        A.mul (t a) i j e (P.x a) ((P.r T).map i y)) :
    Generator (P.complex hm S hs) (P.complex hm (S \ {a}) (after hs hmin))
      (P.complex hm T ht) (t a) where
  q := P.quotient S (S \ {a})
  incl := P.multTo ha h
  surj := P.quotient_surj Set.sdiff_subset
  inj m n e := by subst n; exact inj m
  exact m n e := by subst n; exact P.mult_exact ha h lift m
  chain m n e x := by
    subst n
    exact P.quotient_chain hm Set.sdiff_subset (after hs hmin) m x
  leibniz m n e x := by
    exact P.mult_chain hm ha hmin h pass m n e x

variable [CharZero k]

include ha in
def evenStep (he : Even (t a)) :
    Generator (P.complex hm S hs) (P.complex hm (S \ {a}) (after hs hmin))
      (P.complex hm S hs) (t a) :=
  P.step hm hs ha hmin (Set.Subset.refl S) hs (P.mult_even_inj ha he)
    (fun _ _ hx hz => P.lift_even ha hx hz _) (fun _ _ _ _ => rfl)

include ha in
def oddStep (ho : Odd (t a)) :
    Generator (P.complex hm S hs) (P.complex hm (S \ {a}) (after hs hmin))
      (P.complex hm (S \ {a}) (after hs hmin)) (t a) :=
  P.step hm hs ha hmin Set.sdiff_subset (after hs hmin)
    (P.mult_odd_inj ha Set.sdiff_subset (by simp))
    (fun _ _ hx hz => P.lift_odd ha ho hx hz _) (fun _ _ e y => P.odd_reduce ha ho e y)

end Presentation
end Monodromy.PL.DGA
