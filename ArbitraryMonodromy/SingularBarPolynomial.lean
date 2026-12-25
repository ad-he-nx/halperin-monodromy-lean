module

public import ArbitraryMonodromy.CylinderCone

@[expose] public section

/-! Coefficient control for the polynomial contraction. Polynomial
and dt terms are tracked separately. In a product at most one factor
contributes a dt term, so integration loses at most one ideal factor. -/

noncomputable section
namespace Monodromy.PL.Bar
open Cylinder

variable {B : DGA ℚ} {n i j l : ℕ}

abbrev Family (B : DGA ℚ) := ∀ i, Submodule ℚ (B.obj i)

def Product (U V W : Family B) : Prop :=
  ∀ i j n e x y, x ∈ U i → y ∈ V j → B.mul i j n e x y ∈ W n

namespace Terms

def good (U R : Family B) : ∀ {i} (s : Tag i), coeff B s → Prop
  | _, .scalar, c => (c:ℚ) • B.unit ∈ U 0
  | i, .term _, a => a ∈ U i
  | i+1, .form _, b => b ∈ R i

def sub (U R : Family B) (i : ℕ) : Submodule ℚ (Space B i) :=
  Submodule.span ℚ {z | ∃ (s : Tag i) (x : coeff B s), good U R s x ∧ put B s x = z}

variable {U R V S W T : Family B}

lemma scalar (c : ℚ) (hc : c • B.unit ∈ U 0) : C B c ∈ sub U R 0 :=
  Submodule.subset_span ⟨.scalar,c,hc,rfl⟩

lemma term (r : ℕ) {a : B.obj i} (ha : a ∈ U i) : P B r a ∈ sub U R i :=
  Submodule.subset_span ⟨.term r,a,ha,rfl⟩

lemma form (r : ℕ) {a : B.obj i} (ha : a ∈ R i) : Q B r a ∈ sub U R (i+1) :=
  Submodule.subset_span ⟨.form r,a,ha,rfl⟩

lemma scalar_left (h : Product U V W) (c : ℚ) (x : B.obj i)
    (hc : c • B.unit ∈ U 0) (hx : x ∈ V i) : c • x ∈ W i := by
  have he := h 0 i i (by omega) _ _ hc hx
  rwa [LinearMap.map_smul₂,B.one_mul] at he

lemma scalar_right (h : Product U V W) (x : B.obj i) (c : ℚ)
    (hx : x ∈ U i) (hc : c • B.unit ∈ V 0) : c • x ∈ W i := by
  have he := h i 0 i rfl _ _ hx hc
  rwa [map_smul,B.mul_one] at he

lemma atom (p : Product U V W) (q : Product U S T) (r : Product R V T)
    (e : i+j=n) (s : Tag i) (t : Tag j) (x : coeff B s) (y : coeff B t)
    (hx : good U R s x) (hy : good V S t y) :
    mul B e (put B s x) (put B t y) ∈ sub W T n := by
  cases s with
  | scalar =>
    obtain rfl : n = j := by omega
    rw [mul_C_left]
    cases t with
    | scalar =>
      change (x:ℚ) • C B y ∈ _
      rw [← map_smul]
      apply scalar
      rw [smul_assoc]
      exact scalar_left p _ _ hx hy
    | term u =>
      change (x:ℚ) • P B u y ∈ _
      rw [← map_smul]
      exact term _ (scalar_left p _ _ hx hy)
    | form u =>
      change (x:ℚ) • Q B u y ∈ _
      rw [← map_smul]
      exact form _ (scalar_left q _ _ hx hy)
  | @term i a =>
    cases t with
    | scalar =>
      obtain rfl : n = i := by omega
      rw [mul_C_right]
      change (y:ℚ) • P B a x ∈ _
      rw [← map_smul]
      exact term _ (scalar_right p _ _ hx hy)
    | term b =>
      rw [PP]
      exact term _ (p _ _ _ _ _ _ hx hy)
    | @form j b =>
      obtain rfl : n = i+j+1 := by omega
      rw [PQ]
      exact Submodule.smul_mem _ _ (form _ (q _ _ _ _ _ _ hx hy))
  | @form i a =>
    cases t with
    | scalar =>
      obtain rfl : n = i+1 := by omega
      rw [mul_C_right]
      change (y:ℚ) • Q B a x ∈ _
      rw [← map_smul]
      exact form _ (scalar_right r _ _ hx hy)
    | @term j b =>
      obtain rfl : n = i+j+1 := by omega
      rw [QP]
      exact form _ (r _ _ _ _ _ _ hx hy)
    | form b =>
      rw [QQ]
      exact Submodule.zero_mem _

lemma product (p : Product U V W) (q : Product U S T) (r : Product R V T)
    (e : i+j=n) {x : Space B i} {y : Space B j}
    (hx : x ∈ sub U R i) (hy : y ∈ sub V S j) :
    mul B e x y ∈ sub W T n := by
  induction hx using Submodule.span_induction with
  | zero => rw [LinearMap.map_zero₂]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [LinearMap.map_add₂]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [LinearMap.map_smul₂]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨s,a,ha,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    | mem y hy =>
      obtain ⟨t,b,hb,rfl⟩ := hy
      exact atom p q r e s t a b ha hb

lemma integrate {x : Space B (n+1)} (hx : x ∈ sub U R (n+1)) :
    ev B n (h B n x) ∈ R n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ha
  | mem x hx =>
    obtain ⟨s,a,ha,rfl⟩ := hx
    cases s with
    | term r => rw [h_P,map_zero]; exact Submodule.zero_mem _
    | form r => rw [h_Q,map_smul,ev_P]; exact Submodule.smul_mem _ _ ha

end Terms
end Monodromy.PL.Bar
