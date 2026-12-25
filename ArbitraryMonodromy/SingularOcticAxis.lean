module

public import Mathlib.Tactic.DeriveFintype
public import ArbitraryMonodromy.SingularOcticShrink

@[expose] public section

/-! A two-vertex CW decomposition of each circle, preserved by
negation. The open edges are parametrized by the signed semicircles. -/

noncomputable section
namespace Monodromy.Singular.Octic.Cube
open MappingTorus Set

inductive Label where
  | zero
  | half
  | pos
  | neg
  deriving DecidableEq, Fintype

open Label

def active : Label → Bool
  | pos | neg => true
  | _ => false

def flip : Label → Label
  | pos => neg
  | neg => pos
  | l => l

lemma flip_flip (l : Label) : flip (flip l) = l := by cases l <;> rfl
lemma flip_active (l : Label) : active (flip l) = active l := by cases l <;> rfl

lemma flip_fixed {l : Label} (h : flip l = l) : active l = false := by
  cases l <;> first | rfl | contradiction

def arg (a : Base) : ℝ := (AddCircle.equivIco 1 cut a).val

lemma arg_mem (a : Base) : arg a ∈ Ico cut (cut+1) :=
  (AddCircle.equivIco 1 cut a).property

lemma arg_coe {r : ℝ} (h : r ∈ Ico cut (cut+1)) : arg (r:Base) = r := by
  rw [arg,AddCircle.equivIco_coe_eq h]

lemma coe_arg (a : Base) : (arg a : Base) = a := AddCircle.coe_equivIco

def tag (a : Base) : Label :=
  if arg a = cut then half else if arg a = 0 then zero else if 0 < arg a then pos else neg

def atAxis (l : Label) (t : ℝ) : Base :=
  match l with
  | zero => 0
  | half => (cut:Base)
  | pos => (((1+t)/4 : ℝ):Base)
  | neg => -(((1+t)/4 : ℝ):Base)

def read (a : Base) : ℝ := 4 * |arg a| - 1

lemma atAxis_continuous (l : Label) : Continuous (atAxis l) := by
  cases l
  · exact continuous_const
  · exact continuous_const
  · exact (AddCircle.continuous_mk' _).comp
      (show Continuous (fun t : ℝ => (1+t)/4) by fun_prop)
  · exact ((AddCircle.continuous_mk' _).comp
      (show Continuous (fun t : ℝ => (1+t)/4) by fun_prop)).neg

lemma half_cut : ((1/2 : ℝ):Base) = (cut:Base) := by
  rw [show (1/2 : ℝ) = cut + 1 by unfold cut; ring,AddCircle.coe_add]
  have h : ((1 : ℝ) : Base) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by simp⟩
  rw [h,add_zero]

lemma atAxis_flip (l : Label) (t : ℝ) : atAxis (flip l) t = -atAxis l t := by
  cases l with
  | zero => simp [flip,atAxis]
  | half =>
    change (cut:Base) = -(cut:Base)
    rw [← AddCircle.coe_neg,show -cut = (1/2:ℝ) by unfold cut; ring,half_cut]
  | pos => rfl
  | neg => exact (neg_neg _).symm

lemma tag_zero : tag 0 = zero := by
  have h : arg 0 = 0 := by
    simpa using arg_coe (show (0:ℝ) ∈ Ico cut (cut+1) by constructor <;> norm_num [cut])
  norm_num [tag,h,cut]

lemma tag_half : tag (cut:Base) = half := by
  have h := arg_coe (show cut ∈ Ico cut (cut+1) from ⟨le_rfl,lt_add_one _⟩)
  simp [tag,h]

lemma arg_pos {t : ℝ} (ht : |t| < 1) : arg (atAxis pos t) = (1+t)/4 := by
  apply arg_coe
  obtain ⟨h,h'⟩ := abs_lt.mp ht
  unfold cut
  constructor <;> linarith

lemma arg_neg {t : ℝ} (ht : |t| < 1) : arg (atAxis neg t) = -((1+t)/4) := by
  rw [atAxis,← AddCircle.coe_neg]
  apply arg_coe
  obtain ⟨h,h'⟩ := abs_lt.mp ht
  unfold cut
  constructor <;> linarith

lemma tag_at (l : Label) {t : ℝ} (ht : |t| < 1) : tag (atAxis l t) = l := by
  obtain ⟨h,h'⟩ := abs_lt.mp ht
  cases l with
  | zero => exact tag_zero
  | half => exact tag_half
  | pos =>
    rw [tag,arg_pos ht]
    unfold cut
    split_ifs <;> first | rfl | linarith
  | neg =>
    rw [tag,arg_neg ht]
    unfold cut
    split_ifs <;> first | rfl | linarith

lemma read_at {l : Label} (hl : active l) {t : ℝ} (ht : |t| < 1) :
    read (atAxis l t) = t := by
  obtain ⟨h,h'⟩ := abs_lt.mp ht
  cases l with
  | zero | half => contradiction
  | pos => rw [read,arg_pos ht,abs_of_pos (by linarith : 0 < (1+t)/4)]; ring
  | neg => rw [read,arg_neg ht,abs_neg,abs_of_pos (by linarith : 0 < (1+t)/4)]; ring

lemma at_read (a : Base) : atAxis (tag a) (read a) = a := by
  rw [tag]
  split_ifs with h h' h''
  · exact (congrArg (fun r : ℝ => (r:Base)) h.symm).trans (coe_arg a)
  · exact (AddCircle.coe_zero _).symm.trans
      ((congrArg (fun r : ℝ => (r:Base)) h'.symm).trans (coe_arg a))
  · rw [atAxis,read,abs_of_pos h'',show (1+ (4*arg a-1))/4 = arg a by ring,coe_arg]
  · rw [atAxis,read,abs_of_nonpos (not_lt.mp h''),← AddCircle.coe_neg,
      show -((1+ (4*(-arg a)-1))/4) = arg a by ring,coe_arg]

lemma read_small {a : Base} (ha : active (tag a)) : |read a| < 1 := by
  have hc : arg a ≠ cut := by intro h; simp [tag,h,active] at ha
  have hz : arg a ≠ 0 := by intro h; rw [tag,ite_eq_right hc,ite_eq_left h] at ha; contradiction
  have hlo := lt_of_le_of_ne (arg_mem a).1 (Ne.symm hc)
  have hhi := (arg_mem a).2
  unfold cut at hlo hhi
  rw [read,abs_lt]
  rcases hz.lt_or_gt with h|h
  · rw [abs_of_neg h]; constructor <;> linarith
  · rw [abs_of_pos h]; constructor <;> linarith

lemma inactive {l : Label} (hl : active l = false) (s t : ℝ) :
    atAxis l s = atAxis l t := by cases l <;> first | rfl | contradiction

lemma tag_neg (a : Base) : tag (-a) = flip (tag a) := by
  have h : ∃ t, |t| < 1 ∧ atAxis (tag a) t = a := by
    by_cases ha : active (tag a)
    · exact ⟨_,read_small ha,at_read a⟩
    · exact ⟨0,by norm_num,(inactive (Bool.eq_false_iff.mpr ha) _ _).trans (at_read a)⟩
  obtain ⟨t,ht,he⟩ := h
  have hu := tag_at (flip (tag a)) ht
  rwa [atAxis_flip,he] at hu

lemma edge_end (l : Label) {t : ℝ} (ht : |t| = 1) :
    active (tag (atAxis l t)) = false := by
  have he : t = -1 ∨ t = 1 := by
    rcases le_total t 0 with h|h
    · rw [abs_of_nonpos h] at ht
      exact .inl (by linarith)
    · rw [abs_of_nonneg h] at ht
      exact .inr ht
  rcases he with rfl|rfl <;> cases l <;>
    norm_num [atAxis,tag_zero,tag_half,tag_neg,active,flip,
      show (2:ℝ)/4 = 1/2 by norm_num,half_cut]

end Monodromy.Singular.Octic.Cube
