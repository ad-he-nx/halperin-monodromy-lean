module

public import ArbitraryMonodromy.PellTable
public import ArbitraryMonodromy.PellTransport
public import ArbitraryMonodromy.DescendSphereModel

@[expose] public section

/-! A calculation with three singular classes realizes the graded Pell algebra and action. -/

noncomputable section
namespace Monodromy.Pell.Cup

open Singular Singular.Fib
variable {Y : Type*} [TopologicalSpace Y]

structure Classes (a b : H ℚ Y 2) (t : H ℚ Y 4) : Prop where
  table : Table (single 2 a) (single 2 b) (single 4 t)
  span : ∀ x : H ℚ Y 2, ∃ v : V, x = v.1 • a + v.2 • b
  spans : ∀ x : H ℚ Y 4, ∃ c : ℚ, x = c • t
  outside : ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → Subsingleton (H ℚ Y i)

namespace Classes
variable {a b : H ℚ Y 2} {t : H ℚ Y 4} (h : Classes a b t)
local notation "E" => evalRing (single 2 a) (single 2 b) (single 4 t)

variable [PathConnectedSpace Y]
include h

lemma preimage (i : ℕ) (x : H ℚ Y i) :
    ∃ c : Cup, c ∈ monodromy.grade i ∧ E c = single i x := by
  by_cases h₀ : i = 0
  · subst i
    obtain ⟨r,rfl⟩ := degree_zero x
    exact ⟨_,mem_low r,by rw [eval_low,map_smul,Fib.one_def]⟩
  by_cases h₂ : i = 2
  · subst i
    obtain ⟨v,rfl⟩ := h.span x
    exact ⟨_,mem_mid v,by rw [eval_mid,map_add,map_smul,map_smul]⟩
  by_cases h₄ : i = 4
  · subst i
    obtain ⟨r,rfl⟩ := h.spans x
    exact ⟨_,mem_top r,by rw [eval_top,map_smul]⟩
  exact ⟨0,Submodule.zero_mem _,by rw [(h.outside _ h₀ h₂ h₄).elim x 0,map_zero,map_zero]⟩

lemma onto : Function.Surjective E := by
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | of i x =>
    obtain ⟨c,_,e⟩ := h.preimage i x
    exact ⟨c,e⟩
  | add x y hx hy =>
    obtain ⟨c,rfl⟩ := hx
    obtain ⟨d,rfl⟩ := hy
    exact ⟨c+d,map_add _ _ _⟩

def equiv : Cup ≃ₗ[ℚ] Total ℚ Y := LinearEquiv.ofBijective E ⟨h.table.injective,h.onto⟩

def model : Model ℚ Y Cup :=
  Model.ofAlgebraEquiv (AlgEquiv.ofLinearEquiv h.equiv h.table.mul).symm

lemma embed (i : ℕ) (x : H ℚ Y i) : E (h.model.embed i x) = single i x :=
  h.equiv.apply_symm_apply _

lemma embed_mid (v : V) : h.model.embed 2 (v.1 • a + v.2 • b) = middle v := by
  apply h.table.injective
  rw [h.embed,eval_mid,map_add,map_smul,map_smul]

lemma image (i : ℤ) {c : Cup} (hc : c ∈ monodromy.grade i) : c ∈ h.model.grade i := by
  rw [components i c hc]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · split
      · next hi =>
        subst i
        refine ⟨c.c • oneH ℚ Y,?_⟩
        apply h.table.injective
        rw [h.embed,eval_low,map_smul,Fib.one_def]
      · exact Submodule.zero_mem _
    · split
      · next hi =>
        subst i
        exact ⟨_,h.embed_mid c.mid⟩
      · exact Submodule.zero_mem _
  · split
    · next hi =>
      subst i
      refine ⟨c.top • t,?_⟩
      apply h.table.injective
      rw [h.embed,eval_top,map_smul]
    · exact Submodule.zero_mem _

theorem grades : h.model.grade = monodromy.grade := by
  funext i
  apply le_antisymm _ (fun _ hx => h.image i hx)
  cases i with
  | negSucc i => exact bot_le
  | ofNat i =>
    rintro _ ⟨x,rfl⟩
    obtain ⟨c,hc,e⟩ := h.preimage i x
    have he : c = h.model.embed i x := h.table.injective (e.trans (h.embed i x).symm)
    exact he ▸ hc

def realization (g : C(Y,Y))
    (ha : mapH ℚ g 2 a = (3:ℚ) • a + (2:ℚ) • b)
    (hb : mapH ℚ g 2 b = (4:ℚ) • a + (3:ℚ) • b) : PellExample.Realization g where
  model := h.model
  grades := h.grades
  action x := by
    obtain ⟨v,rfl⟩ := h.span x
    rw [h.embed_mid,on_middle,gen_apply,← h.embed_mid,map_add,map_smul,map_smul,ha,hb,M_apply]
    apply congrArg (h.model.embed 2)
    dsimp
    module

end Classes

end Monodromy.Pell.Cup

