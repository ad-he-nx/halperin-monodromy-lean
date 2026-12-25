module

public import ArbitraryMonodromy.SingularBarExtension
public import ArbitraryMonodromy.SingularShift

@[expose] public section

/-! Generators, indecomposables, and finite type for free graded
algebras, allowing generators in degree one. -/

noncomputable section
namespace Monodromy.PL.Bar

open DGA
open scoped TensorProduct

variable {V : ℕ → ModuleCat.{0} ℚ} {F : DGA ℚ} {n i j l : ℕ}

namespace Free
variable (G : Free V F)

theorem induction (R : ∀ i, F.obj i → Prop)
    (unit : R 0 F.unit)
    (gen : ∀ i v, R (i+1) (G.generator i v))
    (zero : ∀ i, R i 0)
    (add : ∀ i x y, R i x → R i y → R i (x+y))
    (smul : ∀ i (c : ℚ) x, R i x → R i (c • x))
    (mul : ∀ i j n e x y, R i x → R j y → R n (F.mul i j n e x y))
    (i : ℕ) (x : F.obj i) : R i x :=
  G.span (fun i => {
    carrier := {x | R i x}
    zero_mem' := zero i
    add_mem' := fun {x y} => add i x y
    smul_mem' := smul i }) unit gen mul i x

theorem ext {A : DGA ℚ} {f g : F.GradedHom A}
    (h : ∀ i v, f.map _ (G.generator i v) = g.map _ (G.generator i v))
    (i : ℕ) (x : F.obj i) : f.map i x = g.map i x := by
  induction i,x using G.induction with
  | unit => rw [f.map_unit,g.map_unit]
  | gen i v => exact h _ _
  | zero i => rw [map_zero,map_zero]
  | add i x y hx hy => rw [map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,hx]
  | mul i j n e x y hx hy => rw [f.map_mul,g.map_mul,hx,hy]

def part : ∀ i : ℕ, Submodule ℚ (F.obj i)
  | 0 => Submodule.span ℚ {F.unit}
  | n+1 => LinearMap.range (G.generator n) ⊔ F.decomposable (n+1)

lemma present (i : ℕ) (x : F.obj i) : x ∈ G.part i := by
  apply G.span
  · exact Submodule.subset_span (Set.mem_singleton _)
  · intro j v
    exact Submodule.mem_sup_left ⟨v,rfl⟩
  intro i j n e a b ha hb
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · obtain rfl : n = j := by omega
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
      (show a ∈ Submodule.span ℚ {F.unit} from ha)
    rw [LinearMap.map_smul₂,F.one_mul]
    exact Submodule.smul_mem _ _ hb
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain rfl : n = i := by omega
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
      (show b ∈ Submodule.span ℚ {F.unit} from hb)
    rw [map_smul,F.mul_one]
    exact Submodule.smul_mem _ _ ha
  obtain ⟨l,rfl⟩ : ∃ l, n=l+1 := ⟨n-1,by omega⟩
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,j,e,hi,hj,a,b,rfl⟩)

include G in
lemma constants (x : F.obj 0) : ∃ c : ℚ, x = c • F.unit := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show x ∈ Submodule.span ℚ {F.unit} from G.present 0 x)
  exact ⟨c,hc.symm⟩

lemma split (x : F.obj (n+1)) :
    ∃ v, ∃ z ∈ F.decomposable (n+1), G.generator n v + z = x := by
  obtain ⟨_,⟨v,rfl⟩,z,hz,h⟩ := Submodule.mem_sup.mp (G.present _ x)
  exact ⟨v,z,hz,h⟩

def cls (n : ℕ) : V n →ₗ[ℚ] F.Q (n+1) :=
  (F.decomposable (n+1)).mkQ.comp (G.generator n)

theorem cls_surj (n : ℕ) : Function.Surjective (G.cls n) := by
  intro y
  obtain ⟨x,rfl⟩ := (F.decomposable (n+1)).mkQ_surjective y
  obtain ⟨v,z,hz,rfl⟩ := G.split x
  have he : (F.decomposable (n+1)).mkQ z = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr hz
  exact ⟨v,by rw [map_add,he,add_zero];rfl⟩

lemma below_vanish {T : DGA ℚ} (f : F.GradedHom T)
    (h : ∀ i < n, ∀ v, f.map _ (G.generator i v) = 0)
    (i : ℕ) (hi : 0 < i) (hj : i < n+1) (x : F.obj i) : f.map i x = 0 := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨v,z,hz,rfl⟩ := G.split x
      rw [map_add,h i (by omega),zero_add]
      have hp : F.decomposable (i+1) ≤ LinearMap.ker (f.map (i+1)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p,q,e,hp,hq,a,b,rfl⟩
        change f.map _ (F.mul p q _ e a b) = 0
        rw [f.map_mul,ih p (by omega) hp (by omega),LinearMap.map_zero₂]
      exact hp hz

lemma cls_inj (hu : F.unit ≠ 0) (n : ℕ) : Function.Injective (G.cls n) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  have hm : G.generator n v ∈ F.decomposable (n+1) :=
    (Submodule.Quotient.mk_eq_zero _).mp hv
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  let T := Shift.algebra F (n+1)
  let a : T.obj (n+1) := (0,Shift.pick F (n+1) F.unit)
  have ha : a ≠ 0 := fun h => hu (congrArg
    (fun z : Shift.Pair F (n+1) (n+1) => z.2 0 ⟨rfl⟩) h)
  let u : ∀ i, V i →ₗ[ℚ] T.obj (i+1) :=
    fun i => if e : i = n then e.symm ▸ φ.smulRight a else 0
  obtain ⟨f,hf⟩ := G.lift T u
  have hl (i : ℕ) (hi : i < n) (w : V i) : f.map _ (G.generator i w) = 0 := by
    rw [hf]
    simp [u,hi.ne]
  have hp : F.decomposable (n+1) ≤ LinearMap.ker (f.map (n+1)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,e,hp,hq,x,y,rfl⟩
    change f.map _ (F.mul p q _ e x y) = 0
    rw [f.map_mul,G.below_vanish f hl p hp (by omega),LinearMap.map_zero₂]
  have he : f.map _ (G.generator n v) = 0 := hp hm
  rw [hf] at he
  have hx : φ v • a = 0 := by simpa [u] using he
  exact (smul_eq_zero.mp hx).resolve_right ha

def indecomposables (hu : F.unit ≠ 0) (n : ℕ) : V n ≃ₗ[ℚ] F.Q (n+1) :=
  LinearEquiv.ofBijective (G.cls n) ⟨G.cls_inj hu n,G.cls_surj n⟩

private lemma finite_products (fin : ∀ i < n+1, FiniteDimensional ℚ (F.obj i)) :
    FiniteDimensional ℚ (F.decomposable (n+1)) := by
  let J := {p : Fin (n+1) × Fin (n+1) // p.1.val + p.2.val = n+1}
  let U : J → Submodule ℚ (F.obj (n+1)) := fun p =>
    LinearMap.range (TensorProduct.lift (F.mul _ _ _ p.property))
  have hu (p : J) : FiniteDimensional ℚ (U p) := by
    have := fin _ p.val.1.isLt
    have := fin _ p.val.2.isLt
    exact LinearMap.finiteDimensional_range _
  have := Submodule.finiteDimensional_iSup U
  apply Submodule.finiteDimensional_of_le (S₂ := ⨆ p, U p)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  let p : J := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),e⟩
  exact (le_iSup U p) (show F.mul i j (n+1) e x y ∈ U p from
    ⟨x ⊗ₜ[ℚ] y,TensorProduct.lift.tmul x y⟩)

include G in
theorem finite (fin : ∀ i, FiniteDimensional ℚ (V i)) (n : ℕ) :
    FiniteDimensional ℚ (F.obj n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      apply FiniteDimensional.of_surjective (LinearMap.toSpanSingleton ℚ _ F.unit)
      intro x
      obtain ⟨c,hc⟩ := G.constants x
      exact ⟨c,hc.symm⟩
    | succ n =>
      have := finite_products ih
      have := fin n
      apply FiniteDimensional.of_surjective
        ((G.generator n).coprod (F.decomposable (n+1)).subtype)
      intro x
      obtain ⟨v,z,hz,rfl⟩ := G.split x
      exact ⟨(v,⟨z,hz⟩),rfl⟩

end Free

namespace Extension

variable {M : DGA ℚ} (E : Extension M)

def indecomposables (n : ℕ) : M.Q (n+2) ≃ₗ[ℚ] E.F.Q (n+1) :=
  E.free.indecomposables E.unit_ne n

theorem finite (fin : ∀ i, FiniteDimensional ℚ (M.Q (i+2))) (n : ℕ) :
    FiniteDimensional ℚ (E.F.obj n) :=
  E.free.finite fin n

end Extension
end Monodromy.PL.Bar
