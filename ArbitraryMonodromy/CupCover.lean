module

public import ArbitraryMonodromy.ScalarRestriction
public import ArbitraryMonodromy.DescendSmall
public import ArbitraryMonodromy.DescendContractible

@[expose] public section

/-! A product of two classes vanishes if they vanish on complementary members of an open cover. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w z
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {T : Type z} [TopologicalSpace T] {n : ℕ}

namespace Scalar

def inc (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩

lemma relative {U : Set X} (x : H k X (n+1)) (h : mapH k (inc U) (n+1) x = 0) :
    ∃ z : Z k X (n+1), cls z = x ∧ pull (inc U) z = 0 := by
  obtain ⟨a,rfl⟩ := (D k X).onto (n+1) (L k X) x
  obtain ⟨y,hy⟩ := (zero_iff (pull (inc U) a)).mp h
  obtain ⟨b,rfl⟩ := res_surj (inc U) Subtype.val_injective y
  let c := (D k X).incoming n (L k X) b
  have hc : cls c = 0 := (zero_iff c).mpr ⟨b,rfl⟩
  refine ⟨a-c,by rw [map_sub,hc,sub_zero],?_⟩
  rw [map_sub,sub_eq_zero]
  apply Subtype.ext
  exact hy.symm.trans (d_res (inc U) b)

def prod {i j : ℕ} : Z k X i →ₗ[k] Z k X j →ₗ[k] Z k X (i+j) :=
  (D k X).cycleCup (scalarPair k X) _ _ _ rfl

lemma pull_prod {i j : ℕ} (f : C(Y,X)) (x : Z k X i) (y : Z k X j) :
    pull f (prod x y) = prod (pull f x) (pull f y) :=
  Subtype.ext (pre_cup f (scalarPair k X) rfl x.val y.val)

lemma restrict_zero {U : Set X} {x : Z k X n} (hx : pull (inc U) x = 0)
    (a : Simplex X n) (ha : Set.range a ⊆ U) : x.val a = 0 := by
  let b : Simplex U n := ⟨fun p => ⟨a p,ha ⟨p,rfl⟩⟩,a.continuous.subtype_mk _⟩
  exact congrArg (fun z : Z k U n => z.val b) hx

theorem cup_vanish {i j : ℕ} {U V : Set X} (hu : IsOpen U) (hv : IsOpen V)
    (h : U ∪ V = Set.univ) (x : H k X (i+1)) (y : H k X (j+1))
    (hx : mapH k (inc U) _ x = 0) (hy : mapH k (inc V) _ y = 0) : cupH x y = 0 := by
  obtain ⟨a,rfl,ha⟩ := relative x hx
  obtain ⟨b,rfl,hb⟩ := relative y hy
  let z := prod a b
  change cls z = 0
  rw [zero_iff]
  have hU : pull (inc U) z = 0 := by rw [show z = prod a b from rfl,pull_prod,ha,map_zero]; rfl
  have hV : pull (inc V) z = 0 := by rw [show z = prod a b from rfl,pull_prod,hb,map_zero]
  obtain ⟨w,hw,_⟩ := small_exact (k := k) hu hv h (n := i+1+j) z.val z.property
    (fun s hs => hs.elim (restrict_zero hU s) (restrict_zero hV s))
  exact ⟨w,hw⟩

end Scalar

end Monodromy.Singular
