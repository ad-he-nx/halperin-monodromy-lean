module

public import ArbitraryMonodromy.LiftBox
public import ArbitraryMonodromy.FilteredCommute

@[expose] public section

/-! A boundary on either face gives a relative boundary on the entire simplex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData
variable {r q j : ℕ} {V W U : ModuleCat.{u} k}
variable {S : Simplex X t} {e : p+r=t} {h : a+b=n}
    {x : Lift π S a → V} {y : Lift π S b → W}

lemma zero_is_exact (π : C(Y,X)) (S : Simplex X t) (V : ModuleCat.{u} k) (n : ℕ) :
    RelExact (0 : Lift π S n → V) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0,fun _ _ => rfl,map_zero _⟩

lemma RelExact.plus {z w : Lift π S n → V} (hz : RelExact z) (hw : RelExact w) :
    RelExact (z+w) := by
  cases n with
  | zero => rw [RelExact] at *; rw [hz,hw,add_zero]
  | succ n =>
    obtain ⟨a,ha,rfl⟩ := hz
    obtain ⟨b,hb,rfl⟩ := hw
    exact ⟨a+b,fun u hu => by rw [Pi.add_apply,ha u hu,hb u hu,zero_add],map_add _ _ _⟩

lemma RelExact.trans {x y z : Lift π S n → V} (h : RelExact (x-y)) (g : RelExact (y-z)) :
    RelExact (x-z) := by simpa only [sub_add_sub_cancel] using h.plus g

lemma sign_twice {A : Type*} [AddCommGroup A] [Module k A] (i : ℕ) (u : A) :
    (-1:k)^i • (-1:k)^i • u = u := by
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

lemma aw_exact_left (e : p+r=t) (B : V →ₗ[k] W →ₗ[k] U) (h : a+b=n)
    (hx : RelExact (subC π S (front e) V a x)) (hy : RelClosed (subC π S (back e) W b y)) :
    RelExact (aw π S B h x y) := by
  cases a with
  | zero =>
    rw [RelExact] at hx
    rw [aw_vanish e B h (by rw [hx]; exact rel_zero _ _ _ _) hy.1 (.inl hx)]
    exact zero_is_exact _ _ _ _
  | succ a =>
    obtain ⟨z,hz,hx⟩ := hx
    obtain ⟨u,rfl⟩ := extend_sub (front e) (front_inj e) z
    have H : subC π S (front e) V (a+1) (x - d π S V a u) = 0 := by
      rw [map_sub,sub_d,hx,sub_self]
    have K : subC π S (back e) W (b+1) (d π S W b y) = 0 := by rw [sub_d,hy.2]
    have Z := aw_vanish e B h (by rw [H]; exact rel_zero _ _ _ _) hy.1 (.inl H)
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at Z
    rw [Z]
    obtain rfl : a+b+1=n := by omega
    exact ⟨aw π S B rfl u y,aw_relative e B rfl hz hy.1,by
      rw [d_aw,aw_vanish e B _ hz (by rw [K]; exact rel_zero _ _ _ _) (.inr K),smul_zero,add_zero]⟩

lemma aw_exact_right (e : p+r=t) (B : V →ₗ[k] W →ₗ[k] U) (h : a+b=n)
    (hx : RelClosed (subC π S (front e) V a x)) (hy : RelExact (subC π S (back e) W b y)) :
    RelExact (aw π S B h x y) := by
  cases b with
  | zero =>
    rw [RelExact] at hy
    rw [aw_vanish e B h hx.1 (by rw [hy]; exact rel_zero _ _ _ _) (.inr hy)]
    exact zero_is_exact _ _ _ _
  | succ b =>
    obtain ⟨z,hz,hy⟩ := hy
    obtain ⟨u,rfl⟩ := extend_sub (back e) (back_inj e) z
    have H : subC π S (back e) W (b+1) (y - d π S W b u) = 0 := by
      rw [map_sub,sub_d,hy,sub_self]
    have K : subC π S (front e) V (a+1) (d π S V a x) = 0 := by rw [sub_d,hx.2]
    have Z := aw_vanish e B h hx.1 (by rw [H]; exact rel_zero _ _ _ _) (.inr H)
    rw [map_sub,sub_eq_zero] at Z
    rw [Z]
    subst n
    refine ⟨(-1:k)^a • aw π S B rfl x u,?_,?_⟩
    · intro z hh
      rw [Pi.smul_apply,aw_relative e B rfl hx.1 hz z hh,smul_zero]
    · rw [map_smul,d_aw,aw_vanish e B _ (by rw [K]; exact rel_zero _ _ _ _) hz (.inl K),
        zero_add,sign_twice]

end Lift

end Monodromy.Singular
