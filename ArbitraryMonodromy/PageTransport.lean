module

public import ArbitraryMonodromy.Pages

@[expose] public section

/-! When the earlier differentials vanish, the canonical identification
with page two is natural for every morphism of spectral sequences. -/

noncomputable section
namespace Monodromy.Pages
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {C : Type v} {E : Family.{u,v,w} k C}
    {n : ℕ} {M N : C}

lemma Quiet.all (h : Quiet E n) (M : C) (x y : ℤ × ℤ) :
    ((E M).page (number n) (ge_two n)).d x y = 0 := by
  by_cases rel : (ComplexShape.up' (number n, 1 - number n)).Rel x y
  · rw [ComplexShape.up'_Rel] at rel
    subst y
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_zero]
    exact h M x.1 x.2
  · exact ((E M).page _ (ge_two n)).shape x y rel

abbrev Previous (E : Family.{u,v,w} k C) (n : ℕ) := ∀ j < n, Quiet E j

def step (h : Quiet E n) (M : C) (a i : ℤ) : term E (n+1) M a i ≅ term E n M a i :=
  ((E M).iso (number n) (number (n+1)) (a,i) (by unfold number; omega) (ge_two n)).symm ≪≫
    (ShortComplex.LeftHomologyData.ofZeros
      (((E M).page _ (ge_two n)).sc (a,i)) (h.all M _ _) (h.all M _ _)).homologyIso

abbrev atPage (η : E M ⟶ E N) (n : ℕ) (a i : ℤ) :
    term E n M a i ⟶ term E n N a i := (η.hom (number n) (ge_two n)).f (a,i)

lemma step_natural (h : Quiet E n) (η : E M ⟶ E N) (a i : ℤ) :
    atPage (E := E) η (n+1) a i ≫ (step h N a i).hom =
      (step h M a i).hom ≫ atPage (E := E) η n a i := by
  let m := (E M).iso (number n) (number (n+1)) (a,i) (by unfold number; omega) (ge_two n)
  let l := (E N).iso (number n) (number (n+1)) (a,i) (by unfold number; omega) (ge_two n)
  let f := η.hom (number n) (ge_two n)
  have he : atPage (E := E) η (n+1) a i ≫ l.inv =
      m.inv ≫ HomologicalComplex.homologyMap f (a,i) := by
    rw [l.comp_inv_eq, assoc, eq_comm, m.inv_comp_eq]
    exact η.comm _ _ _ (by unfold number; omega) (ge_two n)
  have hc := (ShortComplex.LeftHomologyMapData.ofZeros
    ((HomologicalComplex.shortComplexFunctor _ _ (a,i)).map f)
    (h.all M _ _) (h.all M _ _) (h.all N _ _) (h.all N _ _)).homologyMap_comm
  unfold step
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← assoc, he, assoc, assoc]
  exact congrArg (fun u => m.inv ≫ u) hc

def back (E : Family.{u,v,w} k C) (M : C) (a i : ℤ) :
    ∀ n : ℕ, Previous E n → (term E n M a i ≅ term E 0 M a i)
  | 0, _ => Iso.refl _
  | n+1, h => step (h n (by omega)) M a i ≪≫ back E M a i n (fun j hj => h j (by omega))

lemma back_natural (h : Previous E n) (η : E M ⟶ E N) (a i : ℤ) :
    atPage (E := E) η n a i ≫ (back E N a i n h).hom =
      (back E M a i n h).hom ≫ atPage (E := E) η 0 a i := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [back, back, Iso.trans_hom, Iso.trans_hom, ← assoc, step_natural, assoc, ih, assoc]

lemma differential_natural (η : E M ⟶ E N) (n : ℕ) (a i : ℤ) (x : term E n M a i) :
    d E n N a i ((atPage (E := E) η n a i).hom x) =
      (atPage (E := E) η n (a+number n) (i+(1-number n))).hom (d E n M a i x) := by
  have he := (η.hom (number n) (ge_two n)).comm (a,i) (a+number n,i+(1-number n))
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

end Monodromy.Pages
