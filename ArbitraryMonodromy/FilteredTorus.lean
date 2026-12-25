module

public import ArbitraryMonodromy.FilteredTorusBasis

@[expose] public section

/-! Identification of the coordinate bases in degrees one and two.
The ordered product of the four standard generators is the top
basis vector of the four-torus. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}
open Module Finset

lemma take_empty (n : ℕ) : take (empty n) = one (0 : Fin (n+1)) := by
  apply Subtype.ext
  simp [take,empty,one]

lemma skip_one (i : Fin n) : skip (one i) = one i.succ := by
  apply Subtype.ext
  simp [skip,one,Fin.succEmb]

lemma take_one (i : Fin n) : take (one i) = two 0 i.succ (Fin.succ_pos _) := by
  apply Subtype.ext
  simp [take,one,two,Fin.succEmb]

lemma skip_two (i j : Fin n) (h : i < j) : skip (two i j h) =
    two i.succ j.succ (Fin.succ_lt_succ_iff.mpr h) := by
  apply Subtype.ext
  simp [skip,two,Fin.succEmb]

theorem basis_1 (k : Type) [Field k] {n : ℕ} (i : Fin n) :
    basis k n 1 (one i) = gen k i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [← take_empty,basis_take,basis_zero,multiply_apply,MV.map_one]
      exact scalarProduct_right _
    · rw [← skip_one,basis_skip,ih,gen_succ]

theorem basis_2 (k : Type) [Field k] {n : ℕ} (i j : Fin n) (h : i < j) :
    basis k n 2 (two i j h) = cupH (gen k i) (gen k j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert j
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        exact (lt_irrefl _ h).elim
      · intro h
        rw [← take_one,basis_take,basis_1,multiply_apply,gen_succ]
        rfl
    · intro j
      refine Fin.cases ?_ (fun b => ?_) j
      · intro h
        exact (not_lt_of_ge (Fin.zero_le _) h).elim
      · intro h
        rw [← skip_two a b (Fin.succ_lt_succ_iff.mp h),basis_skip,ih,
          mapH_cup,gen_succ,gen_succ]

def full (n : ℕ) : idx n n := ⟨univ,by simp⟩

lemma take_full (n : ℕ) : take (full n) = full (n+1) := by
  apply Subtype.ext
  ext i
  change i ∈ insert 0 ((univ : Finset (Fin n)).map (Fin.succEmb n)) ↔ i ∈ univ
  refine iff_of_true ?_ (mem_univ i)
  refine Fin.cases (mem_insert_self _ _) (fun j => ?_) i
  exact mem_insert_of_mem (mem_map_of_mem (Fin.succEmb n) (mem_univ j))

lemma basis_three (k : Type) [Field k] : basis k 3 3 (full 3) =
    cupH (gen k (0 : Fin 3)) (cupH (gen k 1) (gen k 2)) := by
  have he : full 2 = two 0 1 (by decide) := by decide
  rw [← take_full 2,basis_take,he,basis_2,multiply_apply,mapH_cup (a:=1) (b:=1),gen_succ,gen_succ]
  rfl

theorem basis_four (k : Type) [Field k] : basis k 4 4 (full 4) =
    cupH (cupH (gen k (0 : Fin 4)) (gen k 1)) (cupH (gen k 2) (gen k 3)) := by
  rw [← take_full 3,basis_take,basis_three,multiply_apply,mapH_cup (a:=1) (b:=2),mapH_cup (a:=1) (b:=1),
    gen_succ,gen_succ,gen_succ]
  exact (scalarProduct_assoc (show 1+1+2=4 from rfl) (show 1+(1+2)=4 from rfl)
    (gen k (0 : Fin 4)) (gen k 1) (cupH (gen k 2) (gen k 3))).symm

theorem top (k : Type) [Field k] :
    cupH (cupH (gen k (0 : Fin 4)) (gen k 1)) (cupH (gen k 2) (gen k 3)) ≠ 0 := by
  rw [← basis_four]
  exact (basis k 4 4).ne_zero _

theorem top_rank (k : Type) [Field k] : Module.finrank k (H k (Space 4) 4) = 1 :=
  (finrank k 4 4).trans (Nat.choose_self _)

end Monodromy.Singular.Torus
