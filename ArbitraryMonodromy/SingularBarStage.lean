module

public import ArbitraryMonodromy.SingularBarCut
public import ArbitraryMonodromy.RationalLift

@[expose] public section

/-! Mapping a minimal tower into its acyclic disk algebra.

Suppose the images of the lower generators are already defined. Send
the next generator v to x(v) + h(dv), where h is the disk contraction
and dv is evaluated using the preceding stage. The correction is
supported on lower indices. Minimality guarantees a decomposable dv,
so its primitive vanishes on the fibre. -/

noncomputable section
namespace Monodromy.PL.Bar.Path
open DGA.Minimal

variable (B : DGA ℚ) {n m i j l : ℕ}

abbrev W (i : ℕ) := (generators B i).V

abbrev total := Disk.algebra (W B)

structure Step (n : ℕ) where
  inc : (model B n).Hom (total B)
  low (i : ℕ) (a : (model B n).obj i) : inc.map i a ∈ Disk.below (W B) n i
  pos (i : ℕ) (hi : 0 < i) (a : (model B n).obj i) : inc.map i a ∈ Disk.ideal (W B) i

def start (hb : B.unit ≠ 0) : Step B 0 where
  inc := initialModel B hb
  low i a := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := (reduced B 0).degreeZero a
      rw [map_smul,DGA.Hom.map_unit]
      exact Submodule.smul_mem _ _ (Disk.below_one _ _)
    | succ i =>
      have he : a = 0 := B.seed_pos (by omega) a
      rw [he,map_zero]
      exact Submodule.zero_mem _
  pos i hi a := by
    have he : a = 0 := B.seed_pos hi a
    rw [he,map_zero]
    exact Submodule.zero_mem _

namespace Step
variable {B} (s : Step B n)

def correction : W B n →ₗ[ℚ] (total B).obj (n+2) :=
  (Disk.h (W B) (n+2)).comp ((s.inc.map (n+3)).comp (generators B n).δ)

lemma correction_d (v : W B n) :
    (total B).d (n+2) (s.correction v) = s.inc.map (n+3) ((generators B n).δ v) := by
  apply Disk.exact
  change (total B).d (n+3) (s.inc.map _ ((generators B n).δ v)) = 0
  rw [← s.inc.map_d,(generators B n).closed,map_zero]

lemma correction_low (v : W B n) :
    s.correction v ∈ Disk.below (W B) n (n+2) := Disk.h_below _ (s.low _ _)

lemma correction_ideal (v : W B n) :
    s.correction v ∈ Disk.ideal (W B) (n+2) := by
  have he : (model B n).decomposable (n+3) ≤ (Disk.ideal (W B) (n+2)).comap
      ((Disk.h (W B) (n+2)).comp (s.inc.map (n+3))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,e,hi,hj,a,b,rfl⟩
    change Disk.h (W B) (n+2) (s.inc.map _ ((model B n).mul i j _ e a b)) ∈ Disk.ideal (W B) (n+2)
    rw [s.inc.map_mul]
    exact Disk.h_ideal _ e (s.pos i hi a) (s.pos j hj b)
  exact he (generated B n _ (by omega) ((generators B n).δ v))

def test : (generators B n).Test where
  T := total B
  base := s.inc
  image := Disk.x (W B) n + s.correction
  differential v := by
    rw [LinearMap.add_apply,map_add,Disk.dx,zero_add,s.correction_d]

def next : Step B (n+1) where
  inc := s.test.lift
  low i a := by
    change s.test.lift.map i a ∈ Disk.below _ _ _
    induction i,a using (generators B n).induction with
    | base i a => exact Disk.below_mono _ (Nat.le_succ n) (s.low i a)
    | gen v =>
      exact Submodule.add_mem _ (Disk.below_x (W B) (Nat.lt_succ_self n) v)
        (Disk.below_mono _ (Nat.le_succ n) (s.correction_low v))
    | add i a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul i c a ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    | mul i j l e a b ha hb =>
      rw [s.test.lift.map_mul]
      exact Disk.below_mul _ _ _ _ _ e _ _ ha hb
  pos i hi a := by
    change s.test.lift.map i a ∈ Disk.ideal _ _
    induction i,a using (generators B n).induction with
    | base i a => exact s.pos i hi a
    | gen v => exact Submodule.add_mem _ (Disk.ideal_x (W B) (i := n) v) (s.correction_ideal v)
    | add i a b ha hb => rw [map_add]; exact Submodule.add_mem _ (ha hi) (hb hi)
    | smul i c a ha => rw [map_smul]; exact Submodule.smul_mem _ _ (ha hi)
    | mul i j l e a b ha hb =>
      rw [s.test.lift.map_mul]
      by_cases h : 0 < i
      · exact Disk.ideal_left _ (U := Disk.whole _) _ _ _ e _ _ (ha h) Submodule.mem_top
      · exact Disk.ideal_right _ (U := Disk.whole _) _ _ _ e _ _ Submodule.mem_top (hb (by omega))

lemma next_edge (a : (model B n).obj i) :
    s.next.inc.map i ((edge B n).map i a) = s.inc.map i a := rfl

lemma next_gen (v : W B n) :
    s.next.inc.map (n+2) ((generators B n).generator v) = Disk.x (W B) n v + s.correction v := rfl

end Step

end Monodromy.PL.Bar.Path
