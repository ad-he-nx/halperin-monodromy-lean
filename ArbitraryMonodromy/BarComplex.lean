module

public import ArbitraryMonodromy.DescendDGAH

/-! Mapping cones and a cochain formulation of comparison. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open CategoryTheory
variable {i j k n : ℕ}

structure Cx where
  obj (n : ℕ) : ModuleCat.{0} ℚ
  d (n : ℕ) : obj n →ₗ[ℚ] obj (n+1)
  dd (n : ℕ) (x : obj n) : d (n+1) (d n x) = 0

def co (A : DGA ℚ) : Cx := ⟨A.obj,A.d,A.dd⟩

namespace Cx

structure Map (X Y : Cx) where
  app (n : ℕ) : X.obj n →ₗ[ℚ] Y.obj n
  comm (n : ℕ) (x : X.obj n) : app (n+1) (X.d n x) = Y.d n (app n x)

variable (X : Cx)

def bd : ∀ {i}, X.obj i → Prop
  | 0, x => x = 0
  | i+1, x => ∃ a : X.obj i, X.d i a = x

def Exact (i : ℕ) := ∀ x : X.obj i, X.d i x = 0 → X.bd x

lemma bd_zero (i : ℕ) : X.bd (0 : X.obj i) := by
  cases i with
  | zero => rfl
  | succ i => exact ⟨0,map_zero _⟩

lemma bd_closed {x : X.obj i} (h : X.bd x) : X.d i x = 0 := by
  cases i with
  | zero => rw [show x = 0 from h,map_zero]
  | succ i => obtain ⟨a,rfl⟩ := h; exact X.dd _ _

lemma bd_add {x y : X.obj i} (h : X.bd x) (g : X.bd y) : X.bd (x+y) := by
  cases i with
  | zero => rw [show x = 0 from h,zero_add]; exact g
  | succ i =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a+b,map_add _ _ _⟩

lemma bd_sub {x y : X.obj i} (h : X.bd x) (g : X.bd y) : X.bd (x-y) := by
  cases i with
  | zero => rw [show y = 0 from g,sub_zero]; exact h
  | succ i =>
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a-b,map_sub _ _ _⟩

variable {X Y Z W : Cx}

namespace Map
variable (f : X.Map Y)

def id (X : Cx) : Map X X := ⟨fun _ => LinearMap.id,fun _ _ => rfl⟩
def comp (g : Y.Map Z) (f : X.Map Y) : Map X Z :=
  ⟨fun n => (g.app n).comp (f.app n),fun n x =>
    (congrArg (g.app _) (f.comm n x)).trans (g.comm _ _)⟩

lemma closed {x : X.obj n} (h : X.d n x = 0) : Y.d n (f.app n x) = 0 := by
  rw [← f.comm,h,map_zero]

lemma boundary {x : X.obj n} (h : X.bd x) : Y.bd (f.app n x) := by
  cases n with
  | zero => rw [show x = 0 from h,map_zero]; exact Y.bd_zero _
  | succ n => obtain ⟨a,rfl⟩ := h; exact ⟨_,(f.comm n a).symm⟩

structure Quasi : Prop where
  inj : ∀ n x, X.d n x = 0 → Y.bd (f.app n x) → X.bd x
  sur : ∀ n y, Y.d n y = 0 → ∃ x, X.d n x = 0 ∧ Y.bd (f.app n x - y)

theorem quasi_bij (hb : ∀ i, Function.Bijective (f.app i)) : f.Quasi where
  inj n x _ h := by
    cases n with
    | zero => exact (hb 0).1 ((show f.app 0 x = 0 from h).trans (map_zero _).symm)
    | succ n =>
      obtain ⟨a,ha⟩ := h
      obtain ⟨b,rfl⟩ := (hb _).2 a
      exact ⟨b,(hb _).1 ((f.comm n b).trans ha)⟩
  sur n y h := by
    obtain ⟨x,rfl⟩ := (hb _).2 y
    exact ⟨x,(hb _).1 ((f.comm n x).trans (h.trans (map_zero _).symm)),
      by rw [sub_self]; exact Y.bd_zero _⟩

variable {f} {g : Y.Map Z}
lemma Quasi.comp (hg : g.Quasi) (hf : f.Quasi) : (g.comp f).Quasi where
  inj n x h e := hf.inj n x h (hg.inj n _ (f.closed h) e)
  sur n y h := by
    obtain ⟨a,d,b⟩ := hg.sur n y h
    obtain ⟨x,dx,c⟩ := hf.sur n a d
    have H := Z.bd_add (g.boundary c) b
    rw [map_sub,sub_add_sub_cancel] at H
    exact ⟨x,dx,H⟩

lemma Quasi.cancel {f : X.Map Y} (hf : f.Quasi) (h : (g.comp f).Quasi) : g.Quasi where
  inj n y d b := by
    obtain ⟨x,dx,c⟩ := hf.sur n y d
    have H := Z.bd_add (g.boundary c) b
    rw [map_sub,sub_add_cancel] at H
    have L := Y.bd_sub (f.boundary (h.inj n x dx H)) c
    rwa [sub_sub_cancel] at L
  sur n z h' := by
    obtain ⟨x,dx,b⟩ := h.sur n z h'
    exact ⟨_,f.closed dx,b⟩

end Map
end Cx

def chain {A B : DGA ℚ} (f : A.Hom B) : (co A).Map (co B) := ⟨f.map,f.map_d⟩

lemma bd_iff {A : DGA ℚ} (x : A.Z n) : (co A).bd x.val ↔ A.toH n x = 0 := by
  cases n with
  | zero =>
    exact ⟨fun h => by rw [show x = 0 from Subtype.ext h,map_zero],
      fun h => congrArg Subtype.val (A.zero_injective (h.trans (map_zero _).symm))⟩
  | succ n => exact (A.zero_iff x).symm

theorem chain_iff {A B : DGA ℚ} (f : A.Hom B) :
    (chain f).Quasi ↔ f.QuasiIso := by
  constructor
  · intro h n
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨x,rfl⟩ := A.onto n x
      exact (bd_iff x).mp (h.inj n x.val x.property ((bd_iff (f.mapZ n x)).mpr hx))
    · intro y
      obtain ⟨y,rfl⟩ := B.onto n y
      obtain ⟨x,dx,b⟩ := h.sur n y.val y.property
      refine ⟨A.toH n ⟨x,dx⟩,sub_eq_zero.mp ?_⟩
      rw [f.mapH_toH,← map_sub,← bd_iff]
      exact b
  · intro h
    constructor
    · intro n x dx b
      let z : A.Z n := ⟨x,dx⟩
      exact (bd_iff z).mpr ((h n).1 (((bd_iff (f.mapZ n z)).mp b).trans (map_zero _).symm))
    · intro n y dy
      let z : B.Z n := ⟨y,dy⟩
      obtain ⟨x,hx⟩ := (h n).2 (B.toH n z)
      obtain ⟨x,rfl⟩ := A.onto n x
      exact ⟨x.val,x.property,(bd_iff (f.mapZ n x - z)).mpr ((map_sub _ _ _).trans
        (sub_eq_zero.mpr hx))⟩

end Monodromy.PL.Bar
