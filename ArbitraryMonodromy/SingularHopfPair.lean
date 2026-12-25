module

public import ArbitraryMonodromy.CylinderCone
public import ArbitraryMonodromy.RationalPullback
public import ArbitraryMonodromy.SingularGeneratorQ

@[expose] public section

/-! The double cone pullback used to compare choices of primitives
in the rational homotopy pairing. -/

noncomputable section
namespace Monodromy.PL.DGA.Pairing
open Cylinder

variable {A B C : DGA ℚ} {n i : ℕ}

abbrev res (A : DGA ℚ) := (cone A).res

def primitive (A : DGA ℚ) (i : ℕ) :
    (cone A).A.obj (i+1) →ₗ[ℚ] (cone A).A.obj i :=
  (cone A).contract.h i

lemma primitive_d (A : DGA ℚ) (z : (cone A).A.obj (i+1))
    (hz : (cone A).A.d _ z = 0) : (cone A).A.d i (primitive A i z) = z := by
  have h := (cone A).contract.succ i z
  change (cone A).A.d i (primitive A i z) +
    primitive A (i+1) ((cone A).A.d (i+1) z) = z at h
  rwa [hz,map_zero,add_zero] at h

variable (f : A.Hom B)

abbrev double := Pullback.algebra (f.comp (res A)) (res B)
abbrev left := Pullback.fst (f.comp (res A)) (res B)
abbrev right := Pullback.snd (f.comp (res A)) (res B)

lemma square (z : (double f).obj i) :
    f.map i ((res A).map i ((left f).map i z)) = (res B).map i ((right f).map i z) :=
  Pullback.square _ _ z

lemma product_closed (z : (double f).Z i) (p : (double f).Hom C) :
    C.d i (p.map i z.val) = 0 := by
  rw [←p.map_d,(double f).closed_of_mem,map_zero]

lemma double_exact (h : Subsingleton (B.H (i+1))) (z : (double f).Z (i+2)) :
    ∃ w, (double f).d (i+1) w = z.val := by
  let a := primitive A (i+1) ((left f).map (i+2) z.val)
  let b := primitive B (i+1) ((right f).map (i+2) z.val)
  have ha : (cone A).A.d (i+1) a = (left f).map (i+2) z.val :=
    primitive_d A _ (product_closed f z (left f))
  have hb : (cone B).A.d (i+1) b = (right f).map (i+2) z.val :=
    primitive_d B _ (product_closed f z (right f))
  let v : B.Z (i+1) := ⟨f.map _ ((res A).map _ a) - (res B).map _ b, by
    change B.d _ (_ - _) = 0
    rw [map_sub,← f.map_d,← (res A).map_d,← (res B).map_d,ha,hb,square,sub_self]⟩
  obtain ⟨u,hu⟩ := (B.zero_iff v).mp (h.elim _ _)
  obtain ⟨t,ht⟩ := (cone B).onto i u
  have he : f.map _ ((res A).map _ a) = (res B).map _ (b + (cone B).A.d i t) := by
    change (res B).map i t = u at ht
    rw [map_add,(res B).map_d,ht,hu]
    change _ = _ + (_ - _)
    abel
  refine ⟨Pullback.pair (f.comp (res A)) (res B) a (b+(cone B).A.d i t) he,?_⟩
  exact Subtype.ext (Prod.ext ha
    (show (cone B).A.d (i+1) (b + (cone B).A.d i t) = _ by
      rw [map_add,DGA.dd,add_zero,hb];rfl))

lemma double_low (h : ∀ i, 0 < i → i ≤ n+1 → Subsingleton (B.H i)) :
    ∀ j, 2 ≤ j → j ≤ n+1 → Subsingleton ((double f).H j) := by
  intro j hj hj'
  obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  have hz (x : (double f).H (i+2)) : x = 0 := by
    obtain ⟨z,rfl⟩ := (double f).onto _ x
    exact ((double f).zero_iff z).mpr (double_exact f (h _ (by omega) (by omega)) z)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Monodromy.PL.DGA.Pairing
