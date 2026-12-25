module

public import ArbitraryMonodromy.FilteredAssemble

@[expose] public section

/-! A natural, unit-preserving cochain map exists from a diagram
with contractions to any diagram with face extension. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
variable {A B : Diagram k} {p q r n i j : ℕ}

abbrev At (A B : Diagram k) (p : ℕ) :=
  ∀ n : ℕ, A.obj p n →ₗ[k] B.obj p n

structure Valid (p : ℕ) (F : At A B p) : Prop where
  unit : F 0 (A.unit p) = B.unit p
  chain (n : ℕ) (x : A.obj p n) : F (n+1) (A.d p n x) = B.d p n (F n x)

def Compatible (p q : ℕ) (F : At A B p) (G : At A B q) : Prop :=
  ∀ (f : Face q p) n x, B.res f n (F n x) = G n (A.res f n x)

structure Map (A B : Diagram k) where
  app (p : ℕ) : At A B p
  valid (p : ℕ) : Valid p (app p)
  natural {p q : ℕ} (f : Face q p) (n : ℕ) (x : A.obj p n) :
    B.res f n (app p n x) = app q n (A.res f n x)

def correct (C : Contract A p) (G : At A B p) : At A B p
  | 0 => (G 0).comp ((C.h 0).comp (A.d p 0)) + C.aug.smulRight (B.unit p)
  | n+1 => (B.d p n).comp ((G n).comp (C.h n)) +
    (G (n+1)).comp ((C.h (n+1)).comp (A.d p (n+1)))

lemma correct_zero (C : Contract A p) (G : At A B p) (x : A.obj p 0) :
    correct C G 0 x = G 0 (C.h 0 (A.d p 0 x)) + C.aug x • B.unit p := rfl

lemma correct_succ (C : Contract A p) (G : At A B p) (n : ℕ) (x : A.obj p (n+1)) :
    correct C G (n+1) x = B.d p n (G n (C.h n x)) +
      G (n+1) (C.h (n+1) (A.d p (n+1) x)) := rfl

lemma correct_valid (C : Contract A p) (G : At A B p) : Valid p (correct C G) where
  unit := by
    rw [correct_zero,A.closed,map_zero,map_zero,C.aug_unit,one_smul,zero_add]
  chain n x := by
    rw [correct_succ,A.dd,map_zero,map_zero,add_zero]
    cases n with
    | zero => rw [correct_zero,map_add,map_smul,B.closed,smul_zero,add_zero]
    | succ n => rw [correct_succ,map_add,B.dd,zero_add]

lemma correct_compatible (C : Contract A p) (G : At A B p) {F : At A B q} (hv : Valid q F)
    (hc : Compatible p q G F) : Compatible p q (correct C G) F := by
  intro f n x
  cases n with
  | zero =>
    rw [correct_zero,map_add,hc f,map_smul,B.res_unit,← hv.unit,← map_smul,
      ← A.res_unit f,← map_smul,← map_add,← map_add,C.zero]
  | succ n =>
    rw [correct_succ,map_add,B.res_d,hc f,hc f,← hv.chain,← A.res_d,
      ← map_add,← map_add,C.succ]

lemma step_map (C : ∀ p, Contract A p) (h : Extend B) :
    Step (T:=At A B) Valid Compatible := by
  intro p F v c
  have he (n : ℕ) := linear_extension h p n
    (fun q hq f => (F q hq n).comp (A.res f n))
    (by
      intro q hq f r hr g x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,c q hq r hr g,A.res_comp])
  choose G hg using he
  refine ⟨correct (C p) G,correct_valid _ _,fun q hq =>
    correct_compatible _ _ (v _ hq) (fun f n x => hg n q hq f x)⟩

def comparison (C : ∀ p, Contract A p) (h : Extend B) : Map A B where
  app := stage Valid Compatible (step_map C h)
  valid p := (stage_ok Valid Compatible (step_map C h) p).1
  natural {p q} f n x := by
    rcases (face_le f).eq_or_lt with he|hl
    · subst q
      rw [face_self f,A.res_id,B.res_id]
    · exact (stage_ok Valid Compatible (step_map C h) p).2 q hl f n x

namespace Map

def id (A : Diagram k) : Map A A where
  app _ _ := LinearMap.id
  valid _ := ⟨rfl,fun _ _ => rfl⟩
  natural _ _ _ := rfl

def comp {C : Diagram k} (g : Map B C) (f : Map A B) : Map A C where
  app p n := (g.app p n).comp (f.app p n)
  valid p := by
    constructor
    · rw [LinearMap.comp_apply,(f.valid p).unit,(g.valid p).unit]
    · intro n x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,(f.valid p).chain,(g.valid p).chain]
  natural f' n x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,g.natural,f.natural]

end Map
end Diagram
end Monodromy.PL
