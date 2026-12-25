module

public import ArbitraryMonodromy.SingularMap

@[expose] public section

/-! Functoriality in the underlying space of singular cohomology with
local coefficients. Cup products commute with pullback on cohomology. -/

noncomputable section
namespace Monodromy.Singular
open Monodromy.LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {E : Type w} [TopologicalSpace E] {L M N : System k X}
    (f : ContinuousMap E X) {n : ℕ}

def preCycles (L : System k X) (n : ℕ) :
    (D k X).cycles n L →ₗ[k] (D k E).cycles n ((pullback f).obj L) :=
  ((pre f L n).comp ((D k X).cycles n L).subtype).codRestrict _ (by
    intro x
    change (D k E).d n ((pullback f).obj L) (pre f L n x.val) = 0
    exact (pre_d f (L := L) x.val).symm.trans ((congrArg (pre f L (n+1))
      (show (D k X).d n L x.val = 0 from x.property)).trans (map_zero _)))

lemma preBoundaries (L : System k X) (n : ℕ) :
    (D k X).boundaries n L ≤
    ((D k E).boundaries n ((pullback f).obj L)).comap (preCycles f L n) := by
  cases n with
  | zero => rw [CochainData.boundaries]; exact bot_le
  | succ n =>
    intro x hx
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
    exact ⟨pre f L n z,Subtype.ext (pre_d f (L := L) z).symm⟩

def preH (L : System k X) (n : ℕ) :
    (D k X).Group n L →ₗ[k] (D k E).Group n ((pullback f).obj L) :=
  ((D k X).boundaries n L).mapQ _ (preCycles f L n) (preBoundaries f L n)

lemma preH_toH (x : (D k X).cycles n L) :
    preH f L n ((D k X).toH n L x) =
      (D k E).toH n ((pullback f).obj L) (preCycles f L n x) := rfl

lemma preH_natural (g : L ⟶ M) (x : (D k X).Group n L) :
    preH f M n ((D k X).change n g x) =
      (D k E).change n ((pullback f).map g) (preH f L n x) := by
  obtain ⟨u,rfl⟩ := (D k X).onto n L x
  rw [CochainData.change_toH,preH_toH,preH_toH,CochainData.change_toH]
  rfl

lemma preH_section (u : Global L) :
    preH f L 0 ((D k X).sectionClass u) = (D k E).sectionClass (u.pullback f) := rfl

theorem preH_cup (c : Pair L M N) {a b t : ℕ} (e : a+b=t)
    (x : (D k X).Group a L) (y : (D k X).Group b M) :
    preH f N t ((D k X).natCup c a b t e x y) =
      (D k E).natCup (c.pullback f) a b t e (preH f L a x) (preH f M b y) := by
  obtain ⟨u,rfl⟩ := (D k X).onto a L x
  obtain ⟨v,rfl⟩ := (D k X).onto b M y
  rw [CochainData.natCup_toH,preH_toH,preH_toH,preH_toH,CochainData.natCup_toH]
  apply congrArg ((D k E).toH _ _)
  exact Subtype.ext (pre_cup f c e u.val v.val)

def pullH (L : System k X) :
    ∀ a : ℤ, ((D k X).H a).obj L →ₗ[k] ((D k E).H a).obj ((pullback f).obj L)
  | .ofNat n => preH f L n
  | .negSucc _ => 0

lemma pullH_natural (g : L ⟶ M) (a : ℤ) (x : ((D k X).H a).obj L) :
    pullH f M a ((((D k X).H a).map g).hom x) =
      (((D k E).H a).map ((pullback f).map g)).hom (pullH f L a x) := by
  cases a with
  | ofNat a => exact preH_natural f g x
  | negSucc a => exact ((D k E).negative _ (by omega) _).elim _ _

theorem pullH_cup (c : Pair L M N) {a b t : ℤ} (e : a+b=t)
    (x : ((D k X).H a).obj L) (y : ((D k X).H b).obj M) :
    pullH f N t ((D k X).intCup c a b t e x y) =
      (D k E).intCup (c.pullback f) a b t e (pullH f L a x) (pullH f M b y) := by
  cases a with
  | negSucc n =>
    rw [((D k X).negative _ (by omega) L).elim x 0,map_zero,LinearMap.zero_apply,map_zero,map_zero,
      map_zero,LinearMap.zero_apply]
  | ofNat a =>
    cases b with
    | negSucc n =>
      rw [((D k X).negative _ (by omega) M).elim y 0,map_zero,map_zero,map_zero,map_zero]
    | ofNat b =>
      cases t with
      | negSucc n => cases e
      | ofNat t => exact preH_cup f c (Int.ofNat.inj e) x y

end Monodromy.Singular
