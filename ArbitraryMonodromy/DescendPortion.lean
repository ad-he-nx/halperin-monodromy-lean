module

public import ArbitraryMonodromy.DescendTransgression

@[expose] public section

/-! A summand of a row selected by an endomorphism of the filtered
complex. Only its kernel on E₁ is needed to identify the summand on E₂. -/

noncomputable section
namespace Monodromy.Singular.Fib
open LocalSystems CategoryTheory Filtered SerreLifting
variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
    {π : C(Y,X)} {L : System k X} {q : ℕ}

structure Portion (π : C(Y,X)) (L : System k X) (q : ℕ)
    (P : Filtered.Hom (T k π) (T k π)) where
  read : ∀ p : ℕ, (T k π).E 1 (p,q) →ₗ[k] Cochains L p
  kernel : ∀ p x, read p x = 0 ↔ P.onE 1 (p,q) x = 0
  image : ∀ p x, (∃ z, read p z = x) ↔ Normalized x
  chain : ∀ p x, (base k X).d p L (read p x) =
    read (p+1) ((T k π).δ (firstRel p q) x)
  projection : ∀ p x, read p (P.onE 1 (p,q) x) = read p x

namespace Portion
variable {P : Filtered.Hom (T k π) (T k π)} (R : Portion π L q P)
local notation "A" => T k π
local notation "D" => base k X

def cycle (p : ℕ) : (A).Z 2 (p,q) →ₗ[k] (D).cycles p L :=
  ((R.read p).comp ((A).forgetZ 1 (p,q))).codRestrict _ (by
    intro x
    change (D).d p L (R.read p ((A).forgetZ 1 (p,q) x)) = 0
    rw [R.chain,forgetZ_cycle,map_zero]
    rfl)

lemma cycle_val (p : ℕ) (x : (A).Z 2 (p,q)) :
    (R.cycle p x).val = R.read p ((A).forgetZ 1 (p,q) x) := rfl

lemma exact {p : ℕ} (x : (A).Z 2 (p,q)) (h : x.val ∈ (A).B 2 (p,q)) :
    (D).toH p L (R.cycle p x) = 0 := by
  cases p with
  | zero =>
    have rel : Filtered.Rel 1 (-1,q) (↑(0:ℕ),q) := by simp [Filtered.Rel]
    obtain ⟨z,hz⟩ := (lift_boundary rel x).mpr h
    have hz0 : z = 0 := (outside π k 1 (-1) q (.inl (by decide))).elim _ _
    rw [hz0,map_zero] at hz
    have he : R.cycle 0 x = 0 := Subtype.ext (by rw [cycle_val,←hz,map_zero];rfl)
    rw [he,map_zero]
  | succ p =>
    obtain ⟨z,hz⟩ := (lift_boundary (firstRel p q) x).mpr h
    exact ((D).zero_iff _).mpr ⟨R.read p z,by rw [R.chain,hz,cycle_val]⟩

def descend (p : ℕ) : (A).E 2 (p,q) →ₗ[k] (D).Group p L :=
  ((A).N 2 (p,q)).liftQ (((D).toH p L).comp (R.cycle p)) (fun x hx => R.exact x hx)

lemma descend_cl (p : ℕ) (x : (A).Z 2 (p,q)) :
    R.descend p ((A).cl 2 (p,q) x) = (D).toH p L (R.cycle p x) := rfl

lemma descend_projection (p : ℕ) (z : (A).E 2 (p,q)) :
    R.descend p (P.onE 2 (p,q) z) = R.descend p z := by
  obtain ⟨x,rfl⟩ := Filtered.repr z
  rw [P.onE_cl,descend_cl,descend_cl]
  exact congrArg ((D).toH p L) (Subtype.ext (R.projection p ((A).forgetZ 1 _ x)))

lemma descend_ker (p : ℕ) (z : (A).E 2 (p,q)) (hz : R.descend p z = 0) :
    P.onE 2 (p,q) z = 0 := by
  obtain ⟨x,rfl⟩ := Filtered.repr z
  rw [descend_cl] at hz
  rw [P.onE_cl,cl_zero]
  cases p with
  | zero =>
    have he := (D).zero_injective L (hz.trans (map_zero _).symm)
    have hv : R.read 0 ((A).forgetZ 1 _ x) = 0 := congrArg Subtype.val he
    have rel : Filtered.Rel 1 (-1,q) (↑(0:ℕ),q) := by simp [Filtered.Rel]
    exact (lift_boundary rel _).mp ⟨0,(map_zero _).trans ((R.kernel 0 _).mp hv).symm⟩
  | succ p =>
    obtain ⟨v,hv⟩ := ((D).zero_iff _).mp hz
    rw [cycle_val] at hv
    have hn : Normalized ((D).d p L v) := by
      rw [hv]
      exact (R.image _ _).mp ⟨_,rfl⟩
    obtain ⟨w,hw,hwe⟩ := (normalization k X).primitive v hn
    obtain ⟨y,rfl⟩ := (R.image _ _).mpr hw
    have e := (R.kernel (p+1) ((A).δ (firstRel p q) y - (A).forgetZ 1 _ x)).mp
      (by rw [map_sub,← R.chain,hwe,hv,sub_self])
    rw [map_sub,sub_eq_zero] at e
    exact (lift_boundary (firstRel p q) _).mp ⟨P.onE 1 _ y,(P.onE_comm _ _ _ _ y).trans e⟩

lemma onto (p : ℕ) : Function.Surjective (R.descend p) := by
  intro z
  obtain ⟨x,rfl⟩ := (D).onto p L z
  obtain ⟨y,hy,he⟩ := (normalization k X).representative x
  obtain ⟨w,hw⟩ := (R.image p _).mpr hy
  have hδ : (A).δ (firstRel p q) (P.onE 1 _ w) = 0 := by
    rw [P.onE_comm,←R.kernel,←R.chain,hw]
    exact y.property
  obtain ⟨t,ht⟩ := lift_cycle (firstRel p q) _ hδ
  refine ⟨(A).cl 2 _ t,?_⟩
  rw [descend_cl,← he]
  exact congrArg ((D).toH p L) (Subtype.ext (by rw [cycle_val,ht,R.projection,hw]))

def range (p : ℕ) : LinearMap.range (P.onE 2 (p,q)) ≃ₗ[k] (D).Group p L :=
  LinearEquiv.ofBijective ((R.descend p).domRestrict _) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨_,z,rfl⟩ hz
      change R.descend p (P.onE 2 (p,q) z) = 0 at hz
      rw [R.descend_projection] at hz
      exact Subtype.ext (R.descend_ker p z hz)
    · intro u
      obtain ⟨z,rfl⟩ := R.onto p u
      exact ⟨⟨_,z,rfl⟩,R.descend_projection p z⟩)

end Portion
end Monodromy.Singular.Fib
