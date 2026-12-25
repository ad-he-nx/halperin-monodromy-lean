module

public import ArbitraryMonodromy.FilteredPair

@[expose] public section

/-! Products of cycles descend to the successive page quotients.
The correction terms involving differentials land one filtration
step deeper by the cycle conditions. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

variable {A D G : Filtered.{u,v} k} {r : ℤ} {i j l : Index}
namespace Pair
variable (P : Pair A D G)

lemma cycles (e : i + j = l) (x : A.Z r i) (y : D.Z r j) :
    P.cup (total i) (total j) x.val y.val ∈ G.Z r l := by
  obtain ⟨hx,hdx⟩ := memZ.mp x.property
  obtain ⟨hy,hdy⟩ := memZ.mp y.property
  subst l
  simp only [memZ,P.leibniz hx hy,total,Prod.fst_add,Prod.snd_add]
  exact ⟨shift_mem (P.product hx hy) le_rfl (by omega),
    Submodule.add_mem _ (shift_mem (P.product hdx hy) (by omega) (by omega))
      (Submodule.smul_mem _ _ (shift_mem (P.product hx hdy) (by omega) (by omega)))⟩

lemma left_zero (e : i + j = l) (x : A.Z r i) (y : D.Z r j) (h : x.val ∈ A.B r i) :
    P.cup (total i) (total j) x.val y.val ∈ G.B r l := by
  obtain ⟨w,hw,he⟩ := memB.mp h
  obtain ⟨hy,hdy⟩ := memZ.mp y.property
  have ep : i.1+j.1 = l.1 := congrArg Prod.fst e
  have en : total i + total j = total l := by subst l; simp [total]; omega
  apply memB.mpr
  refine ⟨_,shift_mem (P.product hw hy) (by omega) (by omega),?_⟩
  rw [P.leibniz hw hy,sub_add_eq_sub_sub,sub_add_cancel]
  have ho := P.product he hy
  rw [map_sub,LinearMap.sub_apply] at ho
  exact Submodule.sub_mem _ (shift_mem ho (by omega) en)
    (Submodule.smul_mem _ _ (shift_mem (P.product hw hdy) (by omega) (by omega)))

lemma sign_mul (n : ℤ) (x : G.C) : Serre.sign k n • Serre.sign k n • x = x := by
  unfold Serre.sign
  split <;> simp

lemma right_zero (e : i + j = l) (x : A.Z r i) (y : D.Z r j) (h : y.val ∈ D.B r j) :
    P.cup (total i) (total j) x.val y.val ∈ G.B r l := by
  obtain ⟨w,hw,he⟩ := memB.mp h
  obtain ⟨hx,hdx⟩ := memZ.mp x.property
  have ep : i.1+j.1 = l.1 := congrArg Prod.fst e
  have en : total i + total j = total l := by subst l; simp [total]; omega
  apply memB.mpr
  refine ⟨_,Submodule.smul_mem _ (Serre.sign k (total i))
    (shift_mem (P.product hx hw) (by omega) (by omega)),?_⟩
  rw [map_smul,P.leibniz hx hw,smul_add,sign_mul,sub_add_eq_sub_sub,sub_add_cancel,sub_right_comm]
  have ho := P.product hx he
  rw [map_sub] at ho
  exact Submodule.sub_mem (G.F (l.1+1) (total l)) (shift_mem ho (by omega) en)
    (Submodule.smul_mem _ _ (shift_mem (P.product hdx hw) (by omega) (by omega)))

def onZ (r : ℤ) (e : i + j = l) : A.Z r i →ₗ[k] D.Z r j →ₗ[k] G.Z r l where
  toFun x := ((P.cup (total i) (total j) x.val).comp (D.Z r j).subtype).codRestrict _
    (P.cycles e x)
  map_add' x y := LinearMap.ext fun z => Subtype.ext (by
    change P.cup _ _ (x.val + y.val) z.val = P.cup _ _ x.val z.val + P.cup _ _ y.val z.val
    rw [map_add,LinearMap.add_apply])
  map_smul' c x := LinearMap.ext fun z => Subtype.ext (by
    change P.cup _ _ (c • x.val) z.val = c • P.cup _ _ x.val z.val
    rw [map_smul,LinearMap.smul_apply])

def onE (r : ℤ) (e : i + j = l) : A.E r i →ₗ[k] D.E r j →ₗ[k] G.E r l :=
  let f := (P.onZ r e).compr₂ (G.cl r l)
  let u := (A.N r i).liftQ f (by
    intro x hx
    apply LinearMap.ext
    intro y
    exact (cl_zero _).mpr (P.left_zero e x y hx))
  ((D.N r j).liftQ u.flip (by
    intro y hy
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := repr x
    exact (cl_zero _).mpr (P.right_zero e z y hy))).flip

lemma onE_cl (e : i + j = l) (x : A.Z r i) (y : D.Z r j) :
    P.onE r e (A.cl r i x) (D.cl r j y) = G.cl r l (P.onZ r e x y) := rfl

lemma onZ_val (e : i + j = l) (x : A.Z r i) (y : D.Z r j) :
    (P.onZ r e x y).val = P.cup (total i) (total j) x.val y.val := rfl

end Pair
end Monodromy.Filtered
