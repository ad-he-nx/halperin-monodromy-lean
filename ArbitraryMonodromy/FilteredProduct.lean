module

public import ArbitraryMonodromy.FilteredMultiply
public import ArbitraryMonodromy.FilteredMap

@[expose] public section

/-! The induced products satisfy the signed Leibniz law on every
page, and the canonical passage through a zero differential preserves
them. -/

noncomputable section
namespace Monodromy.Filtered
open CategoryTheory CategoryTheory.Limits Module
universe u v
variable {k : Type u} [Field k]

open CategoryTheory.Category

lemma project_quiet (S : ShortComplex (ModuleCat.{v} k))
    {U : Type v} [AddCommGroup U] [Module k U]
    (f : U →ₗ[k] S.X₂) (hf : ∀ x, S.g.hom (f x) = 0)
    (a : S.f = 0) (b : S.g = 0) (x : U) :
    (ShortComplex.LeftHomologyData.ofZeros S a b).homologyIso.hom.hom
      (project S f hf x) = f x := by
  let L := ShortComplex.LeftHomologyData.ofZeros S a b
  have he : S.homologyπ ≫ L.homologyIso.hom = S.iCycles :=
    L.homologyπ_comp_homologyIso_hom.trans L.cyclesIso_hom_comp_i
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) (toCycles S f hf x)).trans
    (toCycles_apply S f hf x)

variable {A D G : Filtered.{u,v} k} {r s : ℤ} {i j l : Index}

def identify (A : Filtered.{u,v} k) (i : Index)
    (e : r+1 = s) (hr : 2 ≤ r) (_hs : 2 ≤ s)
    (a : (A.sc r i).f = 0) (b : (A.sc r i).g = 0) : A.E s i →ₗ[k] A.E r i :=
  ((A.sequence 2).iso r s i e hr).inv ≫
    (ShortComplex.LeftHomologyData.ofZeros (A.sc r i) a b).homologyIso.hom |>.hom

lemma identify_cl (hr : 2 ≤ r) (hs : 2 ≤ r+1)
    (a : (A.sc r i).f = 0) (b : (A.sc r i).g = 0) (x : A.Z (r+1) i) :
    A.identify i rfl hr hs a b (A.cl (r+1) i x) = A.forgetZ r i x :=
  project_quiet (A.sc r i) (A.forgetZ r i) (A.sc_cycle r i) a b x

namespace Pair
variable (P : Pair A D G)

theorem identify_cup (e : i + j = l) (eq : r+1 = s) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (a : (A.sc r i).f = 0) (b : (A.sc r i).g = 0)
    (c : (D.sc r j).f = 0) (d : (D.sc r j).g = 0)
    (u : (G.sc r l).f = 0) (v : (G.sc r l).g = 0)
    (x : A.E s i) (y : D.E s j) :
    G.identify l eq hr hs u v (P.onE s e x y) =
      P.onE r e (A.identify i eq hr hs a b x) (D.identify j eq hr hs c d y) := by
  subst s
  obtain ⟨z,rfl⟩ := repr x
  obtain ⟨w,rfl⟩ := repr y
  rw [onE_cl,identify_cl,identify_cl,identify_cl]
  rfl

theorem leibniz_E {i' j' l' : Index} (h : Rel r i i') (k' : Rel r j j') (m : Rel r l l')
    (e : i+j = l) (e' : i'+j = l') (e'' : i+j' = l') (x : A.E r i) (y : D.E r j) :
    G.δ m (P.onE r e x y) =
      P.onE r e' (A.δ h x) y + Serre.sign k (total i) • P.onE r e'' x (D.δ k' y) := by
  obtain ⟨z,rfl⟩ := repr x
  obtain ⟨w,rfl⟩ := repr y
  rw [onE_cl,δ_cl,δ_cl,δ_cl,onE_cl,onE_cl,← map_smul,← map_add]
  apply congrArg (G.cl r l')
  apply Subtype.ext
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,onZ_val,← h.degree,← k'.degree]
  exact P.leibniz (memZ.mp z.property).1 (memZ.mp w.property).1

end Pair
end Monodromy.Filtered
