module

public import ArbitraryMonodromy.FilteredAcyclic
public import ArbitraryMonodromy.DescendLiftFace

@[expose] public section

/-! Cup with the indicator of the face opposite vertex zero is
a primitive vanishing on the other faces. Restricting this primitive
yields the same construction one dimension lower. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

lemma faceCup_tail (e : p+q=n) (x : Lift π t q → V) :
    Tail 1 (faceCup π t V (omitAt p 0) e x) := by
  intro a j h le hm
  obtain ⟨b,rfl⟩ := lift_away le a hm
  have he := subC_faceCup e j 0 le (Nat.zero_le _) x
  rw [ite_eq_right (by omega : j ≠ 0)] at he
  exact congrFun he b

lemma first_faceCup (e : p+q=n) (x : Lift π t q → V) :
    subC π t (omitAt p 0) V n (faceCup π t V (omitAt p 0) e x) =
      baseCup π (side t 0) V e (subC π t (omitAt p 0) V q x) := by
  rw [subC_faceCup e 0 0 (Nat.zero_le _) (Nat.zero_le _),ite_eq_left rfl]

lemma d_first_faceCup (e : p+q=n) {x : Lift π t q → V} (hx : d π t V q x = 0) :
    d π t V n (faceCup π t V (omitAt p 0) e x) =
      baseCup π t V (show p+1+q=n+1 by omega) x := by
  rw [d_faceCup e 0 (Nat.zero_le _) hx,pow_zero,one_smul]

lemma baseCup_zero {s : Simplex X 0} (x : Lift π s q → V) :
    baseCup π s V (zero_add q) x = x := by
  funext a
  have he : a.θ.comp (front (zero_add q)) = OrderHom.id := by
    ext j
    omega
  have hb : back (zero_add q) = OrderHom.id := by
    ext j
    exact zero_add _
  rw [baseCup_apply,ite_eq_left he,hb,face_id]

lemma exact_at_zero {s : Simplex X 0} {x : Lift π s n → V} (hx : d π s V n x = 0) :
    RelExact x ↔ closedClass x hx = 0 := by
  cases n with
  | zero => exact (closedClass_zero x hx).symm
  | succ n =>
    rw [RelExact,closedClass_exact]
    apply exists_congr
    intro y
    have hr : Relative y :=
      fun a ha => (ha (fun _ => ⟨0,by omega⟩)).elim
    exact and_iff_right hr

lemma relExact_zero (π : ContinuousMap Y X) (s : Simplex X p) (V : ModuleCat.{u} k) (n : ℕ) :
    RelExact (π := π) (s := s) (V := V) (n := n) 0 := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0,fun _ _ => rfl,map_zero _⟩

end Monodromy.Singular.Lift
