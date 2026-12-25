module

public import ArbitraryMonodromy.SingularBarHigherKernel

@[expose] public section

/-! A free algebra with zero differential admits a representative map
through any quasi-isomorphism, inducing the prescribed map on
cohomology. Only linear sections on the cocycles are needed. -/

noncomputable section
namespace Monodromy.PL.Bar
open DGA

variable {F A B : DGA ℚ} (h : ∀ i x, F.d i x = 0)
    {V : ℕ → ModuleCat.{0} ℚ} {n i j : ℕ}

def asClass (h : ∀ i x, F.d i x = 0) (n : ℕ) : F.obj n →ₗ[ℚ] F.H n :=
  (F.toH n).comp (LinearMap.id.codRestrict (F.Z n) (h n))

lemma asClass_val (x : F.obj n) : asClass h n x = F.toH n ⟨x,h n x⟩ := rfl

theorem asClass_bijective (n : ℕ) : Function.Bijective (asClass h n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [asClass_val] at hx
    cases n with
    | zero => exact congrArg Subtype.val (F.zero_injective (hx.trans (map_zero _).symm))
    | succ n =>
      obtain ⟨u,hu⟩ := (F.zero_iff _).mp hx
      exact hu.symm.trans (h _ _)
  · intro y
    obtain ⟨z,rfl⟩ := F.onto n y
    exact ⟨z.val,rfl⟩

def classEquiv (n : ℕ) : F.obj n ≃ₗ[ℚ] F.H n := LinearEquiv.ofBijective _ (asClass_bijective h n)

lemma asClass_mul (x : F.obj i) (y : F.obj j) :
    asClass h (i+j) (F.mul i j (i+j) rfl x y) = F.cup i j (asClass h i x) (asClass h j y) := rfl

lemma asClass_map (h' : ∀ i x, A.d i x = 0) (f : F.Hom A) (x : F.obj n) :
    f.mapH n (asClass h n x) = asClass h' n (f.map n x) := rfl

namespace Free
variable (G : Free V F)

lemma map_closed (f : F.GradedHom A) (hgen : ∀ i v, A.d (i+1) (f.map _ (G.generator i v)) = 0)
    (n : ℕ) (x : F.obj n) : A.d n (f.map n x) = 0 := by
  induction n,x using G.induction with
  | unit => rw [f.map_unit,A.closed]
  | gen i v => exact hgen i v
  | zero i => rw [map_zero,map_zero]
  | add i x y hx hy => rw [map_add,map_add,hx,hy,zero_add]
  | smul i c x hx => rw [map_smul,map_smul,hx,smul_zero]
  | mul i j n e x y hx hy =>
    subst n
    rw [f.map_mul,A.leibniz,hx,hy,LinearMap.map_zero₂,map_zero,smul_zero,zero_add]

lemma mapH_ext {f g : F.Hom A}
    (hgen : ∀ i v, f.mapH _ (asClass h _ (G.generator i v)) =
      g.mapH _ (asClass h _ (G.generator i v))) (n : ℕ) (x : F.H n) :
    f.mapH n x = g.mapH n x := by
  obtain ⟨x,rfl⟩ := (asClass_bijective h n).surjective x
  induction n,x using G.induction with
  | unit =>
    rw [asClass_val,f.mapH_toH,g.mapH_toH]
    exact congrArg (A.toH 0) (Subtype.ext (f.map_unit.trans g.map_unit.symm))
  | gen i v => exact hgen i v
  | zero i => rw [map_zero,map_zero,map_zero]
  | add i x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,map_smul,hx]
  | mul i j n e x y hx hy =>
    subst n
    rw [asClass_mul,f.mapH_cup,g.mapH_cup,hx,hy]

include G h in
theorem lift_classes (p : B.Hom A) (q : p.QuasiIso) (f : F.Hom A) :
    ∃ g : F.Hom B, ∀ n x, p.mapH n (g.mapH n x) = f.mapH n x := by
  choose r hr using fun n => LinearMap.exists_rightInverse_of_surjective (B.toH n)
    (LinearMap.range_eq_top.mpr (B.onto n))
  let t (i : ℕ) := (r (i+1)).comp (((p.equiv q (i+1)).symm.toLinearMap).comp
    ((f.mapH (i+1)).comp ((asClass h (i+1)).comp (G.generator i))))
  obtain ⟨u,hu⟩ := G.lift B (fun i => (B.Z (i+1)).subtype.comp (t i))
  have hg (i : ℕ) (v : V i) : B.d (i+1) (u.map _ (G.generator i v)) = 0 := by
    rw [hu]
    exact (t i v).property
  let g : F.Hom B := {
    map := u.map
    map_unit := u.map_unit
    map_mul := u.map_mul
    map_d i a := by rw [h,map_zero,G.map_closed u hg] }
  refine ⟨g,fun n x => ?_⟩
  rw [← LinearMap.comp_apply,←Hom.mapH_comp]
  apply G.mapH_ext h _ n x
  intro i v
  rw [Hom.mapH_comp,LinearMap.comp_apply]
  have e : g.mapH _ (asClass h _ (G.generator i v)) = B.toH _ (t i v) :=
    congrArg (B.toH _) (Subtype.ext (hu i v))
  rw [e]
  let a := f.mapH _ (asClass h _ (G.generator i v))
  change p.equiv q _ (B.toH _ (r _ ((p.equiv q _).symm a))) = a
  exact (congrArg (p.equiv q _) (LinearMap.congr_fun (hr _) _)).trans
    ((p.equiv q _).apply_symm_apply a)

include G h in
theorem compare (p : B.Hom A) (q : p.QuasiIso) (f : F.Hom A) (hf : f.QuasiIso) :
    ∃ g : F.Hom B, g.QuasiIso ∧ ∀ n x, p.mapH n (g.mapH n x) = f.mapH n x := by
  obtain ⟨g,he⟩ := G.lift_classes h p q f
  refine ⟨g,fun n => ⟨fun x y hxy => (hf n).1 ?_,?_⟩,he⟩
  · rw [←he,←he,hxy]
  · intro y
    obtain ⟨x,hx⟩ := (hf n).2 (p.mapH n y)
    exact ⟨x,(q n).1 ((he n x).trans hx)⟩

end Free
end Monodromy.PL.Bar
