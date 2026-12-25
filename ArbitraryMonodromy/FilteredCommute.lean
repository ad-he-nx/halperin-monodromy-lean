module

public import ArbitraryMonodromy.FilteredRightCup

@[expose] public section

/-! Graded commutation with the fundamental class in relative cohomology.
The signs arise by comparing the connecting primitives for cup on the
left and on the right. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t : Simplex X (p+1)}

lemma rightFaceCup_tail (e : q+p=n) (x : Lift π t q → V) :
    Tail 1 (rightFaceCup π t V (omitAt p 0) e x) := by
  intro a j h le hm
  rw [rightFaceCup_apply,ite_eq_right]
  intro he
  let r : Fin (p+1) := ⟨j-1,by omega⟩
  apply hm (back e r)
  calc
    _ = (omitAt p 0 r).val := congrArg Fin.val (DFunLike.congr_fun he r)
    _ = _ := by simp only [omit_val,r]; split <;> omega

lemma first_rightFaceCup (e : q+p=n) (x : Lift π t q → V) :
    subC π t (omitAt p 0) V n (rightFaceCup π t V (omitAt p 0) e x) =
      rightCup π (side t 0) V e (subC π t (omitAt p 0) V q x) := by
  funext a
  change rightFaceCup π t V (omitAt p 0) e x (sub (omitAt p 0) a) = _
  rw [rightFaceCup_apply,rightCup_apply]
  have eq : (sub (omitAt p 0) a).θ.comp (back e) = omitAt p 0 ↔
      a.θ.comp (back e) = OrderHom.id := by
    constructor
    · intro he
      exact OrderHom.ext _ _ (funext fun j => omit_inj p 0 (DFunLike.congr_fun he j))
    · intro he
      exact OrderHom.ext _ _ (funext fun j => congrArg (omitAt p 0) (DFunLike.congr_fun he j))
  rw [if_congr eq rfl rfl]
  rfl

lemma rightCup_zero {s : Simplex X 0} (x : Lift π s q → V) :
    rightCup π s V (add_zero q) x = x := by
  funext a
  have he : a.θ.comp (back (add_zero q)) = OrderHom.id := by ext j; omega
  have hf : front (add_zero q) = OrderHom.id := by ext j; rfl
  rw [rightCup_apply,ite_eq_left he,hf,face_id]

lemma Tail.smul {x : Lift π s n → V} (hx : Tail i x) (c : k) : Tail i (c • x) := by
  intro a j hj le hm
  rw [Pi.smul_apply,hx a j hj le hm,smul_zero]

lemma RelExact.smul {x : Lift π s n → V} (hx : RelExact x) (c : k) :
    RelExact (c • x) := by
  cases n with
  | zero => rw [show x = 0 from hx,smul_zero]; rfl
  | succ n =>
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨c • y,?_,map_smul _ _ _⟩
    exact (tail_zero_iff _).mp (((tail_zero_iff _).mpr hy).smul c)

lemma d_commuting_primitive (e : p+q=n) {x : Lift π t q → V} (hx : d π t V q x = 0) :
    d π t V n ((-1 : k)^q • (rightFaceCup π t V (omitAt p 0) (show q+p=n by omega) x -
      (-1 : k)^(q*p) • faceCup π t V (omitAt p 0) e x)) =
      rightCup π t V (show q+(p+1)=n+1 by omega) x -
        (-1 : k)^(q*(p+1)) • baseCup π t V (show p+1+q=n+1 by omega) x := by
  rw [map_smul,map_sub,map_smul,d_first_rightFaceCup _ hx,d_first_faceCup _ hx,
    smul_sub,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,smul_smul,
    Nat.mul_add,Nat.mul_one,Nat.add_comm (q*p),pow_add]

theorem rightCup_commute (h : FaceIso π V) (e : p+q=n)
    {x : Lift π s q → V} (hx : d π s V q x = 0) :
    RelExact (rightCup π s V (show q+p=n by omega) x -
      (-1:k)^(q*p) • baseCup π s V e x) := by
  induction p generalizing n with
  | zero =>
    have eq : n = q := by omega
    cases eq
    rw [rightCup_zero,baseCup_zero,Nat.mul_zero,pow_zero,one_smul,sub_self]
    exact relExact_zero _ _ _ _
  | succ p ih =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨p+q,by omega⟩
    have eq : p+q=m := by omega
    have he := rightFaceCup_tail (show q+p=m by omega) x
    have hf := (faceCup_tail eq x).smul ((-1:k)^(q*p))
    rw [← d_commuting_primitive eq hx,h.connecting ((he.sub hf).smul _),map_smul,map_sub,
      map_smul,first_rightFaceCup,first_faceCup]
    exact (ih eq (sub_closed hx 0)).smul _

end Monodromy.Singular.Lift
