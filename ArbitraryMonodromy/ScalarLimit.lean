module

public import ArbitraryMonodromy.Spread
public import Mathlib.LinearAlgebra.Projection

@[expose] public section

/-!
A linear way to return from a family of residue fields. Quotient the
product by eventual equality. The scalar specialization maps then give
an actual embedding of the original field. Any linear retraction of
this embedding suffices. No ultrafilter or ring map back is needed.
-/

noncomputable section
namespace Monodromy.Transfer
open Filter
universe u v w
variable {k : Type u} [Field k] {ι : Type v} {l : Filter ι}
    {L : ι → Type w} [∀ i, Field (L i)]

structure Scalars (k : Type u) [Field k] (l : Filter ι) (L : ι → Type w)
    [∀ i, Field (L i)] where
  send : ∀ i, k → L i
  zero : ∀ i, send i 0 = 0
  one : ∀ i, send i 1 = 1
  add : ∀ a b, ∀ᶠ i in l, send i (a+b) = send i a + send i b
  mul : ∀ a b, ∀ᶠ i in l, send i (a*b) = send i a * send i b

namespace Scalars

def null (l : Filter ι) (L : ι → Type w) [∀ i, Field (L i)] : Ideal (∀ i, L i) where
  carrier := {x | ∀ᶠ i in l, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro x y hx hy
    change ∀ᶠ i in l, x i + y i = 0
    filter_upwards [show ∀ᶠ i in l, x i = 0 from hx, show ∀ᶠ i in l, y i = 0 from hy]
      with i a b
    rw [a, b, add_zero]
  smul_mem' := by
    intro c x hx
    change ∀ᶠ i in l, c i * x i = 0
    filter_upwards [show ∀ᶠ i in l, x i = 0 from hx] with i hi
    rw [hi, mul_zero]

abbrev ProductQuot (l : Filter ι) (L : ι → Type w) [∀ i, Field (L i)] :=
  (∀ i, L i) ⧸ null l L

lemma eventual {x y : ∀ i, L i} (h : ∀ᶠ i in l, x i = y i) :
    Ideal.Quotient.mk (null l L) x = Ideal.Quotient.mk (null l L) y := by
  apply Ideal.Quotient.eq.mpr
  change ∀ᶠ i in l, x i - y i = 0
  exact h.mono fun _ => sub_eq_zero.mpr

variable (S : Scalars k l L)

def embed : k →+* ProductQuot l L where
  toFun x := Ideal.Quotient.mk (null l L) (fun i => S.send i x)
  map_zero' := by simp only [S.zero]; exact map_zero (Ideal.Quotient.mk _)
  map_one' := by simp only [S.one]; exact map_one (Ideal.Quotient.mk _)
  map_add' x y := by rw [← map_add]; exact eventual (S.add x y)
  map_mul' x y := by rw [← map_mul]; exact eventual (S.mul x y)

structure Return (S : Scalars k l L) where
  get : (∀ i, L i) →+ k
  agrees : ∀ x y, (∀ᶠ i in l, x i = y i) → get x = get y
  scalar : ∀ a x, get (fun i => S.send i a * x i) = a * get x
  send_get : ∀ a, get (fun i => S.send i a) = a

theorem has_return [l.NeBot] : Nonempty S.Return := by
  have proper : null l L ≠ ⊤ := by
    intro h
    have H : ∀ᶠ i in l, (1 : L i) = 0 := (Ideal.eq_top_iff_one _).mp h
    exact (H.exists.elim fun _ e => one_ne_zero e)
  have : Nontrivial (ProductQuot l L) := Ideal.Quotient.nontrivial_iff.mpr proper
  let := S.embed.toAlgebra
  let r := (Algebra.linearMap k (ProductQuot l L)).leftInverse
  let f := Ideal.Quotient.mk (null l L)
  refine ⟨⟨r.toAddMonoidHom.comp f.toAddMonoidHom, ?_, ?_, ?_⟩⟩
  · intro x y h
    exact congrArg r (eventual h)
  · intro a x
    change r (f ((fun i => S.send i a) * x)) = a * r (f x)
    rw [map_mul]
    change r (algebraMap k (ProductQuot l L) a * f x) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  · intro a
    exact LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (show Function.Injective (Algebra.linearMap k (ProductQuot l L))
        from S.embed.injective)) a

end Scalars
end Monodromy.Transfer

namespace Monodromy.Spread
open Filter MvPolynomial Transfer
variable {k : Type*} [Field k]

open scoped Classical in
def scalar (t : Finset k) (x : k) : K t :=
  if h : x ∈ R t then reduce t ⟨x, h⟩ else 0

lemma scalar_of_mem {t : Finset k} {x : k} (h : x ∈ R t) :
    scalar t x = reduce t ⟨x, h⟩ := by rw [scalar, dite_eq_left h]

lemma pol_const {ι : Type*} (x : k) :
    ∀ᶠ t : Finset k in atTop, pol t (C x : MvPolynomial ι k) = C (scalar t x) := by
  filter_upwards [eventually_contains x] with t ht
  rw [scalar_of_mem ht]
  change pol t (C (incl t ⟨x, ht⟩) : MvPolynomial ι k) = _
  simpa only [map_C] using pol_map t (C (⟨x, ht⟩ : R t) : MvPolynomial ι (R t))

def scalars (k : Type*) [Field k] : Scalars k (atTop : Filter (Finset k)) K where
  send := scalar
  zero t := by rw [scalar_of_mem (R t).zero_mem]; exact map_zero (reduce t)
  one t := by rw [scalar_of_mem (R t).one_mem]; exact map_one (reduce t)
  add a b := by
    filter_upwards [eventually_contains a, eventually_contains b] with t ha hb
    rw [scalar_of_mem ha, scalar_of_mem hb, scalar_of_mem ((R t).add_mem ha hb)]
    exact map_add (reduce t) ⟨a, ha⟩ ⟨b, hb⟩
  mul a b := by
    filter_upwards [eventually_contains a, eventually_contains b] with t ha hb
    rw [scalar_of_mem ha, scalar_of_mem hb, scalar_of_mem ((R t).mul_mem ha hb)]
    exact map_mul (reduce t) ⟨a, ha⟩ ⟨b, hb⟩

end Monodromy.Spread
