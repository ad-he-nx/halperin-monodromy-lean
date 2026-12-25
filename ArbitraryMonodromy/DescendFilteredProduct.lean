module

public import ArbitraryMonodromy.DescendFilteredMap
public import ArbitraryMonodromy.DescendPullback
public import ArbitraryMonodromy.FilteredPair

@[expose] public section

/-! Cup product of homogeneous cochains, inserted into the total product.
The choice of the two projections for a negative degree is immaterial
since the corresponding filtration space is zero. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


def pack (L : System k X) (n : ℕ) : (D.C n).obj L →ₗ[k] D.Total L :=
  LinearMap.single k (fun i => (D.C i).obj L) n

lemma pack_same (n : ℕ) (x : (D.C n).obj L) : D.pack L n x n = x :=
  Pi.single_eq_same (M := fun j => (D.C j).obj L) n x

lemma pack_other {i n : ℕ} (e : i ≠ n) (x : (D.C n).obj L) : D.pack L n x i = 0 :=
  Pi.single_eq_of_ne (M := fun j => (D.C j).obj L) e x

lemma diff_pack (n : ℕ) (x : (D.C n).obj L) :
    D.diff (D.pack L n x) = D.pack L (n+1) (D.d n L x) := by
  funext i
  cases i with
  | zero => rw [D.diff_zero,D.pack_other (by omega)]
  | succ i =>
    rw [D.diff_succ]
    by_cases h : i = n
    · subst i
      rw [D.pack_same,D.pack_same]
    · rw [D.pack_other h,D.pack_other (by omega),map_zero]

lemma map_pack (f : L ⟶ M) (n : ℕ) (x : (D.C n).obj L) :
    D.totalMap f (D.pack L n x) = D.pack M n (((D.C n).map f).hom x) := by
  funext i
  rw [D.totalMap_apply]
  by_cases h : i = n
  · subst i
    rw [D.pack_same,D.pack_same]
  · rw [D.pack_other h,D.pack_other h,map_zero]

def totalCup (c : Pair L M N) (a b : ℤ) :
    D.Total L →ₗ[k] D.Total M →ₗ[k] D.Total N :=
  ((D.cup c a.toNat b.toNat _ rfl).compr₂ (D.pack N _)).compl₁₂
    (LinearMap.proj a.toNat) (LinearMap.proj b.toNat)

lemma totalCup_apply (c : Pair L M N) {a b t : ℕ} (e : a+b=t) (x : D.Total L) (y : D.Total M) :
    D.totalCup c a b x y = D.pack N t (D.cup c a b t e (x a) (y b)) := by
  subst t
  rfl

lemma totalCup_natural {c : Pair L M N} {L' M' N' : System k X} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'} (sq : Square c d f g h)
    (a b : ℤ) (x : D.Total L) (y : D.Total M) :
    D.totalMap h (D.totalCup c a b x y) = D.totalCup d a b (D.totalMap f x) (D.totalMap g y) := by
  simp only [totalCup,LinearMap.compl₁₂_apply,LinearMap.proj_apply,LinearMap.compr₂_apply,
    D.map_pack,D.cup_natural sq,D.totalMap_apply]

lemma sign_nat (a : ℕ) : Serre.sign k a = (-1 : k)^a := by
  unfold Serre.sign
  rcases Nat.even_or_odd a with ha|ha
  · rw [ite_eq_left ((Int.even_natCast _).mpr ha), ha.neg_one_pow]
  · rw [ite_eq_right (by rw [Int.even_natCast]; exact Nat.not_even_iff_odd.mpr ha),ha.neg_one_pow]

lemma totalCup_leibniz (der : D.Leibniz) (c : Pair L M N)
    (a b : ℕ) (x : D.Total L) (y : D.Total M) :
    D.diff (D.totalCup c a b x y) = D.totalCup c (↑a+1) b (D.diff x) y +
      Serre.sign k a • D.totalCup c a (↑b+1) x (D.diff y) := by
  have ha : (↑a : ℤ)+1 = ↑(a+1) := by omega
  have hb : (↑b : ℤ)+1 = ↑(b+1) := by omega
  rw [ha,hb,D.totalCup_apply c (rfl : a+b=a+b),D.diff_pack,
    D.totalCup_apply c (show a+1+b=a+b+1 by omega),D.totalCup_apply c (show a+(b+1)=a+b+1 by omega),
    D.diff_succ,D.diff_succ,sign_nat,der c rfl,map_add,map_smul]

namespace Filtration
variable {D} (P : D.Filtration)

lemma pack_mem {p n : ℤ} {i : ℕ} (e : (i : ℤ) = n)
    {x : (D.C i).obj L} (h : x ∈ P.F p i L) : D.pack L i x ∈ P.space L p n := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [D.pack_same]
    exact ⟨h,fun hn => (hn e).elim⟩
  · rw [D.pack_other hj]
    exact ⟨Submodule.zero_mem _,fun _ => rfl⟩

lemma pack_repr {p : ℤ} {n : ℕ} {x : D.Total L} (h : x ∈ P.space L p n) :
    D.pack L n (x n) = x := by
  funext i
  by_cases e : i = n
  · subst i; rw [D.pack_same]
  · rw [D.pack_other e, (h i).2 (by omega)]

lemma cup_mem (c : Pair L M N) (mult : P.Multiplicative)
    {p q a b : ℤ} {x : D.Total L} {y : D.Total M}
    (hx : x ∈ P.space L p a) (hy : y ∈ P.space M q b) :
    D.totalCup c a b x y ∈ P.space N (p+q) (a+b) := by
  by_cases ha : a < 0
  · rw [P.zero_negative ha hx,map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  by_cases hb : b < 0
  · rw [P.zero_negative hb hy,map_zero]; exact Submodule.zero_mem _
  exact P.pack_mem (show ((↑(a.toNat+b.toNat) : ℤ) = a+b) by omega)
    (mult c rfl (hx a.toNat).1 (hy b.toNat).1)

include P in
lemma cup_diff (c : Pair L M N) (der : D.Leibniz)
    {p q a b : ℤ} {x : D.Total L} {y : D.Total M}
    (hx : x ∈ P.space L p a) (hy : y ∈ P.space M q b) :
    D.diff (D.totalCup c a b x y) = D.totalCup c (a+1) b (D.diff x) y +
      Serre.sign k a • D.totalCup c a (b+1) x (D.diff y) := by
  by_cases ha : a < 0
  · simp [P.zero_negative ha hx]
  by_cases hb : b < 0
  · simp [P.zero_negative hb hy]
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ℤ) = a := ⟨a.toNat,by omega⟩
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n : ℤ) = b := ⟨b.toNat,by omega⟩
  exact D.totalCup_leibniz der c m n x y

/-- Pairing on the total product, giving rise to the page operations. -/
def pair (c : Pair L M N) (mult : P.Multiplicative) (der : D.Leibniz) :
    Filtered.Pair (P.filtered L) (P.filtered M) (P.filtered N) where
  cup := D.totalCup c
  product := P.cup_mem c mult
  leibniz := P.cup_diff c der

end Filtration
end Monodromy.LocalSystems.CochainData
