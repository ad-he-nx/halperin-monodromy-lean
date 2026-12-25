module

public import ArbitraryMonodromy.FilteredTensorMaps

@[expose] public section

/-! The tensor-product contraction is h ⊗ id + (ηε) ⊗ h.
For a cochain map vanishing on the two units this produces a
primitive, with no division and in arbitrary characteristic. -/

noncomputable section
namespace Monodromy.PL
open CategoryTheory
variable {k : Type} [Field k]
namespace Diagram
variable {A C B : Diagram k} {p q r n i j : ℕ}
namespace Tensor

variable (L : Contract A p) (R : Contract C p) (T : At A C B p)

def lift : HAt A C B p
  | i+1,j,n,_ => (T i j n (by omega)).comp (L.h i)
  | 0,j+1,n,_ => ((T 0 j n (by omega)).comp
      (L.aug.smulRight (A.unit p))).compl₂ (R.h j)
  | 0,0,n,e => False.elim (by omega)

lemma lift_left (e : i+1+j=n+1) (x : A.obj p (i+1)) (y : C.obj p j) :
    lift L R T (i+1) j n e x y = T i j n (by omega) (L.h i x) y := rfl

lemma lift_right (e : 0+(j+1)=n+1) (x : A.obj p 0) (y : C.obj p (j+1)) :
    lift L R T 0 (j+1) n e x y =
      T 0 j n (by omega) (L.aug x • A.unit p) (R.h j y) := rfl

lemma boundary_lift_left (hc : Chain T) (e : i+1+j=n+1)
    (x : A.obj p (i+1)) (y : C.obj p j) :
    boundary (lift L R T) (i+1) j (n+1) e x y = T (i+1) j (n+1) e x y := by
  rw [boundary_apply,post_succ,lift_left,lift_left,lift_left,hc,pow_succ,
    mul_neg_one,neg_smul,add_right_comm,add_neg_cancel_right,
    ← LinearMap.map_add₂,L.succ]

lemma boundary_lift_right (hc : Chain T) (e : 0+(j+1)=n+1)
    (x : A.obj p 0) (y : C.obj p (j+1)) :
    boundary (lift L R T) 0 (j+1) (n+1) e x y = T 0 (j+1) (n+1) e x y := by
  rw [boundary_apply,post_succ,lift_right,lift_left,lift_right,hc,map_smul,
    A.closed,smul_zero,LinearMap.map_zero₂,zero_add,pow_zero,one_smul,one_smul,
    add_comm _ (T _ _ _ _ (L.h _ _) _),add_assoc,← map_add,R.succ,
    ← LinearMap.map_add₂,L.zero]

lemma boundary_lift_zero (hu : T 0 0 0 rfl (A.unit p) (C.unit p) = 0)
    (x : A.obj p 0) (y : C.obj p 0) :
    boundary (lift L R T) 0 0 0 rfl x y = T 0 0 0 rfl x y := by
  rw [boundary_apply,post_zero,zero_add,lift_left,lift_right,pow_zero,one_smul]
  have he := congrArg (T 0 0 0 rfl (L.aug x • A.unit p)) (R.zero y)
  rw [map_add,map_smul (T 0 0 0 rfl (L.aug x • A.unit p)),LinearMap.map_smul₂ (T 0 0 0 rfl) _ _ (C.unit p),hu,
    smul_zero,smul_zero,add_zero] at he
  rw [he,← LinearMap.map_add₂,L.zero]

lemma boundary_lift (hc : Chain T) (hu : T 0 0 0 rfl (A.unit p) (C.unit p) = 0)
    (e : i+j=n) (x : A.obj p i) (y : C.obj p j) :
    boundary (lift L R T) i j n e x y = T i j n e x y := by
  cases i with
  | succ i =>
    obtain rfl : n = i+j+1 := by omega
    exact boundary_lift_left L R T hc _ _ _
  | zero =>
    cases j with
    | succ j =>
      obtain rfl : n = j+1 := by omega
      exact boundary_lift_right L R T hc _ _ _
    | zero =>
      subst n
      exact boundary_lift_zero L R T hu _ _

lemma lift_face (f : Face q p) (hv : ∀ i j n e x y, B.res f n (T i j n e x y) = 0)
    (e : i+j=n+1) (x : A.obj p i) (y : C.obj p j) :
    B.res f n (lift L R T i j n e x y) = 0 := by
  cases i with
  | succ i => rw [lift_left,hv]
  | zero =>
    cases j with
    | zero => omega
    | succ j => rw [lift_right,hv]

end Tensor
end Diagram
end Monodromy.PL
