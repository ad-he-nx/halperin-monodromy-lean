module

public import ArbitraryMonodromy.FilteredHirschTest
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Every element of an odd-generator extension has a unique
expression as a constant coefficient plus a linear monomial. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l p q r : ℕ}

namespace Hirsch

variable (z : A.Z (n+1))

def linearPart (i : ℕ) : Submodule k ((E z).obj i) :=
  if h : n ≤ i then LinearMap.range (monomial z (show n+(i-n)=i by omega)) else ⊥

lemma monomial_mem (e : n+i=l) (x : A.obj i) : monomial z e x ∈ linearPart z l := by
  obtain rfl : i = l-n := by omega
  rw [linearPart,dite_eq_left (show n ≤ l by omega)]
  exact LinearMap.mem_range_self _ _

lemma linear_cases {x : (E z).obj i} (hx : x ∈ linearPart z i) :
    x = 0 ∨ ∃ (j : ℕ) (e : n+j=i) (b : A.obj j), x = monomial z e b := by
  unfold linearPart at hx
  split at hx
  · obtain ⟨b,rfl⟩ := hx
    exact .inr ⟨_,_,_,rfl⟩
  · exact .inl hx

lemma monomial_mul (e : n+i=p) (f : p+j=l) (a : A.obj i) (b : A.obj j) :
    (E z).mul p j l f (monomial z e a) ((ι z).map j b) =
      monomial z (show n+(i+j)=l by omega) (A.mul i j (i+j) rfl a b) := by
  rw [monomial_apply,monomial_apply,(ι z).map_mul,(E z).assoc_to _ (q:=i+j) rfl]

lemma linear_coeff (e : i+j=l) {x : (E z).obj i} (hx : x ∈ linearPart z i) (b : A.obj j) :
    (E z).mul i j l e x ((ι z).map j b) ∈ linearPart z l := by
  rcases linear_cases z hx with rfl|⟨t,f,a,rfl⟩
  · rw [LinearMap.map_zero₂]
    exact Submodule.zero_mem _
  rw [monomial_mul]
  exact monomial_mem _ _ _

lemma coeff_linear (e : i+j=l) (a : A.obj i) {y : (E z).obj j} (hy : y ∈ linearPart z j) :
    (E z).mul i j l e ((ι z).map i a) y ∈ linearPart z l := by
  rw [(E z).comm_to]
  exact Submodule.smul_mem _ _ (linear_coeff _ _ hy _)

variable [CharZero k]

lemma square (hn : Odd n) : (E z).mul n n (n+n) rfl (ε z) (ε z) = 0 := by
  have he := (E z).comm n n (ε z) (ε z)
  rw [(hn.mul hn).neg_one_pow,neg_one_smul] at he
  apply (smul_eq_zero.mp (show (2:k) • (E z).mul n n (n+n) rfl (ε z) (ε z) = 0 from ?_)).resolve_left
    (by norm_num)
  rw [two_smul,add_eq_zero_iff_eq_neg]
  exact he

lemma ε_monomial (hn : Odd n) (e : n+i=j) (f : n+j=l) (x : A.obj i) :
    (E z).mul n j l f (ε z) (monomial z e x) = 0 := by
  rw [monomial_apply,← (E z).assoc_to (p:=n+n) rfl e (show n+n+i=l by omega),
    square z hn,LinearMap.map_zero₂]

lemma linear_mul_linear (hn : Odd n) (e : i+j=l) {x : (E z).obj i} {y : (E z).obj j}
    (hx : x ∈ linearPart z i) (hy : y ∈ linearPart z j) :
    (E z).mul i j l e x y = 0 := by
  rcases linear_cases z hx with rfl|⟨t,f,a,rfl⟩
  · exact LinearMap.map_zero₂ _ _
  rcases linear_cases z hy with rfl|⟨u,g,b,rfl⟩
  · exact map_zero _
  rw [monomial_apply z g,
    ← (E z).assoc_to (p:=i+n) rfl g (show i+n+u=l by omega),
    (E z).comm_to _ (monomial z f a) (ε z),ε_monomial z hn,smul_zero,
    LinearMap.map_zero₂]

def normal (i : ℕ) : Submodule k ((E z).obj i) :=
  LinearMap.range ((ι z).map i) ⊔ linearPart z i

lemma normal_mul (hn : Odd n) (e : i+j=l) {x : (E z).obj i} {y : (E z).obj j}
    (hx : x ∈ normal z i) (hy : y ∈ normal z j) :
    (E z).mul i j l e x y ∈ normal z l := by
  obtain ⟨_,⟨a,rfl⟩,x,hx₁,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨_,⟨b,rfl⟩,y,hy₁,rfl⟩ := Submodule.mem_sup.mp hy
  rw [LinearMap.map_add₂,map_add,map_add,linear_mul_linear z hn e hx₁ hy₁,add_zero,← (ι z).map_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right (coeff_linear z e _ hy₁)))
    (Submodule.mem_sup_right (linear_coeff z e hx₁ _))

omit [CharZero k] in
lemma scalar_generator (v : k) :
    (single z).generator v = v • monomial z (i:=0) rfl A.unit := by
  erw [monomial_apply,(ι z).map_unit,(E z).mul_one]
  exact (congrArg (single z).generator (show v = v • (1:k) by simp)).trans
    (map_smul (single z).generator v (1:k))

lemma normal_all (hn : Odd n) (i : ℕ) (x : (E z).obj i) : x ∈ normal z i := by
  induction i,x using (single z).induction with
  | base i x => exact Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
  | gen v =>
    erw [scalar_generator z v]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (monomial_mem _ _ _))
  | add _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul _ c _ hx => exact Submodule.smul_mem _ c hx
  | mul _ _ _ e _ _ hx hy => exact normal_mul z hn e hx hy

theorem below (hn : Odd n) (hi : i < n) (x : (E z).obj i) :
    ∃ a : A.obj i, x = (ι z).map i a := by
  have h := normal_all z hn i x
  rw [normal,linearPart,dite_eq_right (not_le.mpr hi),sup_bot_eq] at h
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

theorem decompose (hn : Odd n) (e : n+i=l) (x : (E z).obj l) :
    ∃ (a : A.obj l) (b : A.obj i), x = (ι z).map l a + monomial z e b := by
  obtain rfl : i = l-n := by omega
  have h := normal_all z hn l x
  rw [normal,linearPart,dite_eq_left (show n ≤ l by omega),Submodule.mem_sup] at h
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := h
  exact ⟨a,b,rfl⟩

end Hirsch
end Monodromy.PL.DGA
