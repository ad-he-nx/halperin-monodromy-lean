module

public import ArbitraryMonodromy.FilteredCommute
public import ArbitraryMonodromy.LiftAW

@[expose] public section

/-! Alexander–Whitney factorizations for the product calculation.
The criterion on both pieces of the base simplex is exactly the
criterion on the middle face of the uncut simplex. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

variable {t r j : ℕ} {W U : ModuleCat.{u} k}

lemma cover_front_back (e : p+r=t) (ρ : Fin (t+1) →o Fin (t+1)) :
    ρ = OrderHom.id ↔ ρ.comp (front e) = front e ∧ ρ.comp (back e) = back e := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨hf,hb⟩
    apply OrderHom.ext
    funext a
    by_cases h : a.val ≤ p
    · obtain ⟨b,rfl⟩ : ∃ b, front e b = a := ⟨⟨a.val,by omega⟩,Fin.ext rfl⟩
      exact DFunLike.congr_fun hf b
    · obtain ⟨b,rfl⟩ : ∃ b, back e b = a :=
        ⟨⟨a.val-p,by omega⟩,Fin.ext (by simp only [back_val]; omega)⟩
      exact DFunLike.congr_fun hb b

lemma middle_condition (e : p+r=t) (f : (p+q)+(r+j) = n) (g : (q+t)+j = n)
    (θ : Fin (n+1) →o Fin (t+1)) :
    (θ.comp (front g)).comp (back (show q+t=q+t from rfl)) = OrderHom.id ↔
      (θ.comp (front f)).comp (back (show q+p=p+q by omega)) = front e ∧
      (θ.comp (back f)).comp (front (show r+j=r+j from rfl)) = back e := by
  let α := (front g).comp (back (show q+t=q+t from rfl))
  have ha : α.comp (front e) = (front f).comp (back (show q+p=p+q by omega)) := by
    ext a
    rfl
  have hb : α.comp (back e) = (back f).comp (front (show r+j=r+j from rfl)) := by
    ext a
    simp only [α,OrderHom.comp_coe,Function.comp_apply,front_val,back_val]
    omega
  change θ.comp α = OrderHom.id ↔ _
  rw [cover_front_back e]
  change θ.comp (α.comp (front e)) = front e ∧ θ.comp (α.comp (back e)) = back e ↔ _
  rw [ha,hb]
  rfl

theorem aw_rightFaceCup {s : Simplex X t} (B : V →ₗ[k] W →ₗ[k] U) (e : p+r=t)
    (u : Lift π s q → V) (v : Lift π s j → W) :
    aw π s B (show (p+q)+(r+j)=t+(q+j) by omega)
      (rightFaceCup π s V (front e) (show q+p=p+q by omega) u)
      (faceCup π s W (back e) rfl v) =
    aw π s B (show (q+t)+j=t+(q+j) by omega) (rightCup π s V rfl u) v := by
  classical
  have f : (p+q)+(r+j)=t+(q+j) := by omega
  have g : (q+t)+j=t+(q+j) := by omega
  have ha : (front f).comp (front (show q+p=p+q by omega)) =
      (front g).comp (front (show q+t=q+t from rfl)) := by ext a; rfl
  have hb : (back f).comp (back (show r+j=r+j from rfl)) = back g := by
    ext a
    simp only [OrderHom.comp_coe,Function.comp_apply,back_val]
    omega
  funext z
  rw [aw_apply,aw_apply,rightFaceCup_apply,faceCup_apply,rightCup_apply,
    face_face,face_face,face_face,ha,hb]
  have hc := middle_condition e f g z.θ
  change _ ↔ (z.face (front f)).θ.comp _ = front e ∧
      (z.face (back f)).θ.comp _ = back e at hc
  by_cases h : (z.face (front g)).θ.comp (back (show q+t=q+t from rfl)) = OrderHom.id
  · rw [ite_eq_left h,ite_eq_left (hc.mp h).1,ite_eq_left (hc.mp h).2]
  · rw [ite_eq_right h]
    rcases not_and_or.mp (mt hc.mpr h) with hf | hb'
    · rw [ite_eq_right hf,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
    · rw [ite_eq_right hb',map_zero,map_zero,LinearMap.zero_apply]

theorem aw_baseCup {s : Simplex X t} (B : V →ₗ[k] W →ₗ[k] U)
    (u : Lift π s q → V) (v : Lift π s j → W) :
    aw π s B (show (t+q)+j=t+(q+j) by omega) (baseCup π s V rfl u) v =
    baseCup π s U rfl (aw π s B rfl u v) := by
  classical
  have f : (t+q)+j=t+(q+j) := by omega
  have g : t+(q+j)=t+(q+j) := rfl
  have hf : (front f).comp (front (show t+q=t+q from rfl)) = front g := by ext a; rfl
  have ha : (front f).comp (back (show t+q=t+q from rfl)) =
      (back g).comp (front (show q+j=q+j from rfl)) := by ext a; rfl
  have hb : (back g).comp (back (show q+j=q+j from rfl)) = back f := by
    ext a
    simp only [OrderHom.comp_coe,Function.comp_apply,back_val]
    omega
  funext z
  have he : (z.face (front f)).θ.comp (front (show t+q=t+q from rfl)) =
      z.θ.comp (front g) := congrArg (z.θ.comp) hf
  rw [aw_apply,baseCup_apply,baseCup_apply,aw_apply,face_face,face_face,face_face,ha,hb,he]
  split <;> simp

end Monodromy.Singular.Lift
