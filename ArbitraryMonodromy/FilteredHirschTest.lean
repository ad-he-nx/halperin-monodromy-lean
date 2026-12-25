module

public import ArbitraryMonodromy.FilteredSquareZero
public import ArbitraryMonodromy.DescendDGACup
public import ArbitraryMonodromy.SingularGeneratorInduction

@[expose] public section

/-! A one-generator Hirsch extension, and independence of the
constant and linear summands via a test in the jet algebra. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l p q r : ℕ}

def single (z : A.Z (n+1)) : A.Generators n where
  V := ModuleCat.of k k
  δ := (LinearMap.id : k →ₗ[k] k).smulRight z.val
  closed c := by
    change A.d _ ((c : k) • z.val) = 0
    rw [map_smul,A.closed_of_mem,smul_zero]

namespace Hirsch

variable (z : A.Z (n+1))

abbrev E := (single z).adjoin
abbrev ι := (single z).incl
abbrev ε := (single z).generator (1:k)

lemma dε : (E z).d n (ε z) = (ι z).map (n+1) z.val := by
  refine ((single z).generator_d (1:k)).trans ?_
  change (ι z).map _ ((1:k) • z.val) = _
  rw [one_smul]

def monomial (e : n+i=l) : A.obj i →ₗ[k] (E z).obj l :=
  ((E z).mul n i l e (ε z)).comp ((ι z).map i)

lemma monomial_apply (e : n+i=l) (x : A.obj i) :
    monomial z e x = (E z).mul n i l e (ε z) ((ι z).map i x) := rfl

open SquareZero

section
variable (A : DGA k) (n : ℕ)

def inj (i : ℕ) : A.obj i →ₗ[k] (algebra A n).obj i :=
  LinearMap.prod LinearMap.id 0

lemma inj_mul (e : i+j=l) (x : A.obj i) (y : A.obj j) :
    inj A n l (A.mul i j l e x y) =
      (algebra A n).mul i j l e (inj A n i x) (inj A n j y) := by
  apply Prod.ext
  · rfl
  change (0 : M A n l) = act A n i j l e 0 y +
    (-1:k)^(i*j) • act A n j i l (by omega) 0 x
  rw [LinearMap.map_zero₂,LinearMap.map_zero₂,smul_zero,zero_add]

def base : A.Hom (algebra A n).jet where
  map i := LinearMap.prod (inj A n i) ((inj A n (i+1)).comp (A.d i))
  map_d i a := by
    apply Prod.ext
    · rfl
    change inj A n _ (A.d _ (A.d _ a)) = 0
    rw [A.dd,map_zero]
  map_unit := by
    apply Prod.ext
    · rfl
    change inj A n _ (A.d _ A.unit) = 0
    rw [A.closed,map_zero]
  map_mul i j l e x y := by
    subst l
    apply Prod.ext
    · exact inj_mul A n _ x y
    change inj A n _ (A.d _ (A.mul _ _ _ rfl x y)) = _
    rw [A.leibniz,map_add,map_smul,inj_mul,inj_mul]
    rfl

def symbol : Pair A n n :=
  (0,fun t => if h : t.val = 0 then h.symm ▸ A.unit else 0)

lemma symbol_apply : (symbol A n).2 ⟨0,rfl⟩ = A.unit := by
  simp only [symbol,dite_true]

end

def test : (single z).Test where
  T := (algebra A n).jet
  base := base A n
  image := (LinearMap.id : k →ₗ[k] k).smulRight
    (show (algebra A n).jet.obj n from (symbol A n,inj A n (n+1) z.val))
  differential c := by
    apply Prod.ext
    · exact (map_smul (inj A n _) (show k from c) z.val).symm
    change (0 : (algebra A n).obj (n+2)) = inj A n _ (A.d _ ((show k from c) • z.val))
    rw [map_smul,A.closed_of_mem,smul_zero,map_zero]

def decode (i : ℕ) : (E z).obj i →ₗ[k] Pair A n i :=
  (LinearMap.fst k ((algebra A n).obj i) ((algebra A n).obj (i+1))).comp
    ((test z).lift.map i)

lemma decode_ι (a : A.obj i) : decode z i ((ι z).map i a) = (a,0) := rfl

lemma decode_ε : decode z n (ε z) = symbol A n := by
  change (1:k) • (symbol A n) = _
  rw [one_smul]

lemma decode_mul (e : i+j=l) (x : (E z).obj i) (y : (E z).obj j) :
    decode z l ((E z).mul i j l e x y) =
      SquareZero.mul A n i j l e (decode z i x) (decode z j y) := by
  change ((test z).lift.map l ((single z).adjoin.mul i j l e x y)).1 = _
  rw [(test z).lift.map_mul]
  rfl

lemma decode_monomial (e : n+i=l) (b : A.obj i) :
    (decode z l (monomial z e b)).2 ⟨i,e⟩ = b := by
  rw [monomial_apply,decode_mul,decode_ε,decode_ι]
  change (act A n n i l e (symbol A n).2 b +
    (-1:k)^(n*i) • act A n i n l (by omega) 0 0) ⟨i,e⟩ = b
  rw [LinearMap.map_zero₂,smul_zero,add_zero,act_apply A n e (p:=0) rfl e (symbol A n).2 b,
    symbol_apply,A.one_mul]

theorem independent (e : n+i=l) (a : A.obj l) (b : A.obj i)
    (h : (ι z).map l a + monomial z e b = 0) : a = 0 ∧ b = 0 := by
  have ht := congrArg (decode z l) h
  rw [map_add,decode_ι,map_zero] at ht
  have hb : b = 0 := by
    have hu := congrArg (fun x : Pair A n l => x.2 ⟨i,e⟩) ht
    change 0 + (decode z l (monomial z e b)).2 ⟨i,e⟩ = 0 at hu
    rwa [decode_monomial,zero_add] at hu
  rw [hb,map_zero,map_zero,add_zero] at ht
  exact ⟨congrArg Prod.fst ht,hb⟩

end Hirsch
end Monodromy.PL.DGA
