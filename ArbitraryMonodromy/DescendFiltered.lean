module

public import ArbitraryMonodromy.CochainData
public import ArbitraryMonodromy.FilteredPage

@[expose] public section

/-! A decreasing filtration on cochains gives a filtered complex in the
single ambient product of all cochains. The filtration spaces themselves
are homogeneous. Negative degrees consequently have only the zero element. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


/-- A filtration by subcomplexes, natural in the coefficient system. -/
structure Filtration where
  F : ∀ (_p : ℤ) (n : ℕ) (L : System k X), Submodule k ((D.C n).obj L)
  mono : ∀ {p q n L}, p ≤ q → F q n L ≤ F p n L
  differential : ∀ {p n L x}, x ∈ F p n L → D.d n L x ∈ F p (n+1) L
  map : ∀ {p n L M} (f : L ⟶ M) {x}, x ∈ F p n L → ((D.C n).map f).hom x ∈ F p n M

/-- Single ambient module of the filtered complex. -/
abbrev Total (L : System k X) := ∀ n : ℕ, (D.C n).obj L

def diff : D.Total L →ₗ[k] D.Total L where
  toFun x
    | 0 => 0
    | n+1 => D.d n L (x n)
  map_add' x y := by
    funext j
    cases j with
    | zero => exact (zero_add _).symm
    | succ n => exact map_add (D.d n L) _ _
  map_smul' c x := by
    funext j
    cases j with
    | zero => exact (show c • (0 : (D.C 0).obj L) = 0 from smul_zero c).symm
    | succ n => exact map_smul (D.d n L) c _

lemma diff_zero (x : D.Total L) : D.diff x 0 = 0 := rfl
lemma diff_succ (x : D.Total L) (n : ℕ) : D.diff x (n+1) = D.d n L (x n) := rfl

lemma diff_square (x : D.Total L) : D.diff (D.diff x) = 0 := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact map_zero (D.d 0 L)
    | succ n => exact D.dd n L (x n)

def totalMap (f : L ⟶ M) : D.Total L →ₗ[k] D.Total M where
  toFun x n := ((D.C n).map f).hom (x n)
  map_add' x y := funext fun n => map_add _ (x n) (y n)
  map_smul' c x := funext fun n => map_smul _ c (x n)

lemma totalMap_apply (f : L ⟶ M) (x : D.Total L) (n : ℕ) :
    D.totalMap f x n = ((D.C n).map f).hom (x n) := rfl

lemma diff_map (f : L ⟶ M) (x : D.Total L) :
    D.diff (D.totalMap f x) = D.totalMap f (D.diff x) := by
  funext j
  cases j with
  | zero => exact (map_zero ((D.C 0).map f).hom).symm
  | succ n => exact D.d_natural n f (x n)

namespace Filtration

variable {D} (P : D.Filtration)

def Multiplicative : Prop :=
  ∀ {L M N} (c : Pair L M N) {p q a b t} (e : a+b=t) {x y}, x ∈ P.F p a L → y ∈ P.F q b M →
    D.cup c a b t e x y ∈ P.F (p+q) t N

def space (L : System k X) (p n : ℤ) : Submodule k (D.Total L) where
  carrier := {x | ∀ i : ℕ, x i ∈ P.F p i L ∧ ((i : ℤ) ≠ n → x i = 0)}
  zero_mem' := fun i => ⟨Submodule.zero_mem _,fun _ => rfl⟩
  add_mem' {x y} hx hy i :=
    ⟨Submodule.add_mem _ (hx i).1 (hy i).1,fun hi => by
      rw [Pi.add_apply,(hx i).2 hi,(hy i).2 hi,zero_add]⟩
  smul_mem' c x hx i :=
    ⟨Submodule.smul_mem _ c (hx i).1,fun hi => by rw [Pi.smul_apply,(hx i).2 hi,smul_zero]⟩

lemma space_d {p n : ℤ} {x : D.Total L} (h : x ∈ P.space L p n) :
    D.diff x ∈ P.space L p (n+1) := by
  intro i
  cases i with
  | zero => exact ⟨Submodule.zero_mem _,fun _ => rfl⟩
  | succ i =>
    refine ⟨P.differential (h i).1,fun hi => ?_⟩
    rw [D.diff_succ,(h i).2 (by omega),map_zero]

lemma space_map (f : L ⟶ M) {p n : ℤ} {x : D.Total L} (h : x ∈ P.space L p n) :
    D.totalMap f x ∈ P.space M p n := by
  intro i
  exact ⟨P.map f (h i).1,fun hi => by rw [D.totalMap_apply,(h i).2 hi,map_zero]⟩

/-- The filtered object whose pages are constructed in FilteredPage. -/
def filtered (L : System k X) : Filtered.{u,w} k where
  C := ModuleCat.of k (D.Total L)
  d := D.diff
  F := P.space L
  square := D.diff_square
  mono h _ hx i := ⟨P.mono h (hx i).1,(hx i).2⟩
  differential := P.space_d

lemma mem_F {p n : ℤ} (x : D.Total L) :
    x ∈ (P.filtered L).F p n ↔ ∀ i : ℕ, x i ∈ P.F p i L ∧ ((i : ℤ) ≠ n → x i = 0) := Iff.rfl

lemma zero_negative {p n : ℤ} (hn : n < 0) {x : D.Total L} (h : x ∈ P.space L p n) :
    x = 0 := funext fun i => (h i).2 (by omega)

end Filtration
end Monodromy.LocalSystems.CochainData
