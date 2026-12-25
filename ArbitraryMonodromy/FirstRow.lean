module

public import ArbitraryMonodromy.SingularCollapse
public import ArbitraryMonodromy.DescendNormal

@[expose] public section

/-! Reducing the second-page comparison to the geometric first-page
calculation. A row is identified with the normalized singular cochains.
For the moment we separate out the two normalization statements. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory Filtered
universe u v
variable {k : Type u} [Field k] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {π : ContinuousMap Y X} {M L : System k X} {i : ℤ}

abbrev base (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :=
  (data k X).cochains

abbrev Normalized {n : ℕ} (x : ((base k X).C n).obj L) := (data k X).Normal x

lemma firstRel (n : ℕ) (i : ℤ) : Filtered.Rel 1 (↑n,i) (↑(n+1),i) := by
  simp [Filtered.Rel]

/-- Row at fixed fibre degree i, with the first differential. -/
structure FirstRow (π : ContinuousMap Y X) (M L : System k X) (i : ℤ) where
  read : ∀ n : ℕ, (complex k π M).E 1 (n,i) →ₗ[k] ((base k X).C n).obj L
  injective : ∀ n, Function.Injective (read n)
  image : ∀ n x, (∃ z, read n z = x) ↔ Normalized x
  chain : ∀ n x, (base k X).d n L (read n x) =
    read (n+1) ((complex k π M).δ (firstRel n i) x)

structure Normalization (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] : Prop where
  representative : ∀ {L : System k X} {n} (x : (base k X).cycles n L),
    ∃ y : (base k X).cycles n L, Normalized y.val ∧
      (base k X).toH n L y = (base k X).toH n L x
  primitive : ∀ {L : System k X} {n} (x : ((base k X).C n).obj L),
    Normalized ((base k X).d n L x) → ∃ y, Normalized y ∧
      (base k X).d n L y = (base k X).d n L x

namespace FirstRow
variable (R : FirstRow π M L i)
local notation "A" => complex k π M
local notation "D" => base k X

def cycle (n : ℕ) : (A).Z 2 (n,i) →ₗ[k] (D).cycles n L :=
  ((R.read n).comp ((A).forgetZ 1 (n,i))).codRestrict _ (by
    intro x
    change (D).d n L (R.read n ((A).forgetZ 1 (n,i) x)) = 0
    rw [R.chain,forgetZ_cycle,map_zero])

lemma cycle_val (n : ℕ) (x : (A).Z 2 (n,i)) :
    (R.cycle n x).val = R.read n ((A).forgetZ 1 (n,i) x) := rfl

lemma exact {n : ℕ} (x : (A).Z 2 (n,i)) (h : x.val ∈ (A).B 2 (n,i)) :
    (D).toH n L (R.cycle n x) = 0 := by
  cases n with
  | zero =>
    have rel : Filtered.Rel 1 (-1,i) (↑(0:ℕ),i) := by simp [Filtered.Rel]
    obtain ⟨z,hz⟩ := (lift_boundary rel x).mpr h
    have hz0 : z = 0 := (ModuleCat.isZero_iff_subsingleton.mp
      (quadrant π M 1 (-1) i (.inl (by decide)))).elim _ _
    rw [hz0,map_zero] at hz
    have he : R.cycle 0 x = 0 := Subtype.ext (by rw [cycle_val,← hz,map_zero]; rfl)
    rw [he,map_zero]
  | succ n =>
    obtain ⟨z,hz⟩ := (lift_boundary (firstRel n i) x).mpr h
    apply ((D).zero_iff _).mpr
    exact ⟨R.read n z,by rw [R.chain,hz,cycle_val]⟩

def descend (n : ℕ) : (A).E 2 (n,i) →ₗ[k] (D).Group n L :=
  ((A).N 2 (n,i)).liftQ (((D).toH n L).comp (R.cycle n)) (fun x hx => R.exact x hx)

lemma descend_cl (n : ℕ) (x : (A).Z 2 (n,i)) :
    R.descend n ((A).cl 2 (n,i) x) = (D).toH n L (R.cycle n x) := rfl

theorem bijective (normal : Normalization k X) (n : ℕ) : Function.Bijective (R.descend n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z h
    obtain ⟨x,rfl⟩ := Filtered.repr z
    rw [descend_cl] at h
    apply (cl_zero x).mpr
    cases n with
    | zero =>
      have he := (D).zero_injective L (h.trans (map_zero _).symm)
      have hz := congrArg Subtype.val he
      rw [cycle_val] at hz
      have rel : Filtered.Rel 1 (-1,i) (↑(0:ℕ),i) := by simp [Filtered.Rel]
      apply (lift_boundary rel x).mp
      refine ⟨0,?_⟩
      rw [map_zero]
      exact R.injective 0 ((map_zero _).trans hz.symm)
    | succ n =>
      obtain ⟨v,hv⟩ := ((D).zero_iff _).mp h
      rw [cycle_val] at hv
      have hn : Normalized ((D).d n L v) := by
        rw [hv]
        exact (R.image _ _).mp ⟨_,rfl⟩
      obtain ⟨w,hw,hwe⟩ := normal.primitive v hn
      obtain ⟨y,rfl⟩ := (R.image _ _).mpr hw
      apply (lift_boundary (firstRel n i) x).mp
      exact ⟨y,R.injective _ (by rw [← R.chain,hwe,hv])⟩
  · intro z
    obtain ⟨x,rfl⟩ := (D).onto n L z
    obtain ⟨y,hy,he⟩ := normal.representative x
    obtain ⟨w,hw⟩ := (R.image n _).mpr hy
    have hδ : (A).δ (firstRel n i) w = 0 := by
      apply R.injective (n+1)
      rw [← R.chain,hw,map_zero]
      exact y.property
    obtain ⟨t,ht⟩ := lift_cycle (firstRel n i) w hδ
    refine ⟨(A).cl 2 _ t,?_⟩
    rw [descend_cl,← he]
    exact congrArg ((D).toH n L) (Subtype.ext (by rw [cycle_val,ht,hw]))

end FirstRow
end Monodromy.Singular
