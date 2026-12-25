module

public import ArbitraryMonodromy.FilteredTail

@[expose] public section

/-! A face restriction inducing an isomorphism on cohomology is
surjective on cocycles and has acyclic kernel. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

def closedClass (x : Lift π s n → V) (hx : d π s V n x = 0) : H π s V n :=
  (D k π s).toH n (constant Unit V) ⟨x,hx⟩

lemma closedClass_zero (x : Lift π s 0 → V) (hx : d π s V 0 x = 0) :
    closedClass x hx = 0 ↔ x = 0 := by
  constructor
  · intro h
    have e : (⟨x,hx⟩ : (D k π s).cycles 0 (constant Unit V)) = 0 :=
      (D k π s).zero_injective _ (h.trans (map_zero _).symm)
    exact congrArg Subtype.val e
  · rintro rfl
    exact map_zero ((D k π s).toH 0 _)

lemma closedClass_exact (x : Lift π s (n+1) → V) (hx : d π s V (n+1) x = 0) :
    closedClass x hx = 0 ↔ ∃ y, d π s V n y = x :=
  (D k π s).zero_iff (L := constant Unit V) (n := n) ⟨x,hx⟩

lemma closedClass_sub (x y : Lift π s n → V)
    (hx : d π s V n x = 0) (hy : d π s V n y = 0) :
    closedClass (x-y) (by rw [map_sub,hx,hy,sub_zero]) =
      closedClass x hx - closedClass y hy :=
  map_sub ((D k π s).toH n (constant Unit V)) ⟨x,hx⟩ ⟨y,hy⟩

lemma closedClass_restrict (i : ℕ) {x : Lift π t n → V} (hx : d π t V n x = 0) :
    closedClass (subC π t (omitAt p i) V n x) (sub_closed hx i) =
      subH π t (omitAt p i) V n (closedClass x hx) := rfl

lemma FaceIso.lift_class (h : FaceIso π V) (t : Simplex X (p+1)) (hi : i ≤ p+1)
    (x : Lift π (side t i) n → V) (hx : d π (side t i) V n x = 0) :
    ∃ (y : Lift π t n → V) (hy : d π t V n y = 0),
      closedClass (subC π t (omitAt p i) V n y) (sub_closed hy i) = closedClass x hx := by
  obtain ⟨a,ha⟩ := (h t i hi n).surjective (closedClass x hx)
  obtain ⟨y,rfl⟩ := (D k π t).onto n (constant Unit V) a
  exact ⟨y.val,y.property,ha⟩

lemma FaceIso.lift_closed (h : FaceIso π V) (t : Simplex X (p+1)) (hi : i ≤ p+1)
    (x : Lift π (side t i) n → V) (hx : d π (side t i) V n x = 0) :
    ∃ y : Lift π t n → V, d π t V n y = 0 ∧ subC π t (omitAt p i) V n y = x := by
  obtain ⟨y,hy,he⟩ := h.lift_class t hi x hx
  have hc := (closedClass_sub _ _ (sub_closed hy i) hx).trans (sub_eq_zero.mpr he)
  cases n with
  | zero => exact ⟨y,hy,sub_eq_zero.mp ((closedClass_zero _ _).mp hc)⟩
  | succ n =>
    obtain ⟨z,hz⟩ := (closedClass_exact _ _).mp hc
    refine ⟨y - d π t V n (extendSide t i z),?_,?_⟩
    · rw [map_sub,hy,d_d,sub_zero]
    · rw [map_sub,sub_d,sub_extend,hz,sub_sub_cancel]

lemma FaceIso.detect (h : FaceIso π V) (hi : i ≤ p+1)
    {x : Lift π t n → V} (hx : d π t V n x = 0) :
    closedClass (subC π t (omitAt p i) V n x) (sub_closed hx i) = 0 ↔
      closedClass x hx = 0 := by
  rw [closedClass_restrict i hx]
  exact ⟨fun e => (h t i hi n).injective (e.trans (map_zero _).symm),
    fun e => by rw [e,map_zero]⟩

lemma FaceIso.one_side (h : FaceIso π V)
    {x : Lift π t n → V} (hx : d π t V n x = 0)
    (he : subC π t (omitAt p (p+1)) V n x = 0) :
    TailExact (π := π) (s := t) (V := V) (p+1) x := by
  let i := p+1
  have hi : i ≤ p+1 := le_rfl
  have e : closedClass x hx = 0 := (h.detect hi hx).mp (by
    unfold closedClass
    have hz : (⟨_,sub_closed hx i⟩ : (D k π (side t i)).cycles n (constant Unit V)) = 0 :=
      Subtype.ext he
    exact (congrArg ((D k π (side t i)).toH n (constant Unit V)) hz).trans (map_zero _))
  cases n with
  | zero => exact (closedClass_zero x hx).mp e
  | succ n =>
    obtain ⟨y,rfl⟩ := (closedClass_exact x hx).mp e
    have hr : d π (side t i) V n (subC π t (omitAt p i) V n y) = 0 := by
      rw [← sub_d,he]
    obtain ⟨z,hz,hzy⟩ := h.lift_closed t hi _ hr
    refine ⟨y-z,?_,by rw [map_sub,hz,sub_zero]⟩
    intro a j hj le hm
    have ej : j = p+1 := by omega
    subst j
    obtain ⟨b,rfl⟩ := lift_away le a hm
    exact sub_eq_zero.mpr (congrFun hzy b).symm

end Monodromy.Singular.Lift
