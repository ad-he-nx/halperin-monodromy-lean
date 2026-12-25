module

public import ArbitraryMonodromy.PureDegree

@[expose] public section

/-! The polynomial summand of the pure model. Every term of exterior
degree zero is polynomial. The differential relations in that summand
are exactly the ideal of the equations, even after fixing the weight. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {n : ℤ} {w : ι → ℤ}

def insertPoly : ∀ F : Seq, S →ₗ[k] space F
  | [] => LinearMap.id
  | _ :: F => (insertPoly F).prod 0

def readPoly : ∀ F : Seq, space F →ₗ[k] S
  | [] => LinearMap.id
  | _ :: F => (readPoly F).comp (LinearMap.fst k _ _)

lemma insert_cons (f : S × ℤ) (x : S) :
    insertPoly (f::F) x = (insertPoly F x,0) := rfl

lemma read_pair (f : S × ℤ) (x y : space F) :
    readPoly (f::F) (x,y) = readPoly F x := rfl

lemma read_insert (F : Seq) (x : S) : readPoly F (insertPoly F x) = x := by
  induction F with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma insert_closed (F : Seq) (x : S) : d F (insertPoly F x) = 0 := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    erw [insert_cons,d_pair,ih,map_zero,map_zero,zero_add,neg_zero]
    rfl

lemma insert_mem (F : Seq) {x : S} (hx : IsWeightedHomogeneous w x n) :
    insertPoly F x ∈ part w F 0 n := by
  induction F with
  | nil => exact hx
  | cons f F ih => exact part_pair.mpr ⟨ih,Submodule.zero_mem _⟩

lemma read_mem {x : space F} (hx : x ∈ part w F 0 n) :
    IsWeightedHomogeneous w (readPoly F x) n := by
  induction F with
  | nil => exact hx
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    exact ih (part_pair.mp hx).1

lemma insert_read {x : space F} (hx : x ∈ part w F 0 n) : insertPoly F (readPoly F x) = x := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    obtain ⟨hx,hy⟩ := part_pair.mp hx
    rw [outside (Or.inl (by decide))] at hy
    exact Prod.ext (ih hx) (show y = 0 from hy).symm

lemma read_scale (g : S) (x : space F) : readPoly F (scale F g x) = g * readPoly F x := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    exact ih x

lemma scale_insert (g x : S) : scale F g (insertPoly F x) = insertPoly F (g*x) := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    erw [insert_cons,scale_pair,ih,map_zero,insert_cons]

abbrev relations (F : Seq) := Ideal.ofList (F.map Prod.fst)

lemma read_boundary (x : space F) : readPoly F (d F x) ∈ relations F := by
  induction F with
  | nil => exact Ideal.zero_mem _
  | cons f F ih =>
    obtain ⟨x,y⟩ := x
    erw [d_pair f x y,read_pair,map_add,read_scale]
    have h : relations F ≤ relations (f::F) := by
      apply Ideal.span_mono
      intro g hg
      exact List.mem_cons_of_mem _ hg
    apply Ideal.add_mem _ (h (ih x))
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

lemma insert_gen {f : S × ℤ} (hf : f ∈ F) : ∃ x : space F, d F x = insertPoly F f.1 := by
  induction F with
  | nil => simp at hf
  | cons g F ih =>
    rcases List.mem_cons.mp hf with rfl|hf
    · refine ⟨(0,insertPoly F 1),?_⟩
      erw [d_pair,insert_closed,scale_insert,map_zero,mul_one,zero_add,neg_zero]
      rfl
    · obtain ⟨x,hx⟩ := ih hf
      refine ⟨(x,0),?_⟩
      erw [d_pair,hx,map_zero,map_zero,add_zero,neg_zero]
      rfl

lemma insert_boundary {g : S} (hg : g ∈ relations F) :
    ∃ x : space F, d F x = insertPoly F g := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact insert_gen hf
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add g h _ _ ig ih =>
    obtain ⟨x,hx⟩ := ig
    obtain ⟨y,hy⟩ := ih
    exact ⟨x+y,by rw [map_add,hx,hy,map_add]⟩
  | smul a g _ ih =>
    obtain ⟨x,hx⟩ := ih
    exact ⟨scale F a x,by rw [d_scale,hx,scale_insert]; rfl⟩

theorem boundary_iff (hf : Homogeneous w F) {x : space F} (hx : x ∈ part w F 0 n) :
    readPoly F x ∈ relations F ↔ ∃ y ∈ part w F 1 n, d F y = x := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := insert_boundary h
    refine ⟨_,projected (w := w) (i := 1) (n := n) y,?_⟩
    rw [← project_d hf,hy,insert_read hx]
    exact project_of_mem hx
  · rintro ⟨y,_,rfl⟩
    exact read_boundary y

end Monodromy.Pure
