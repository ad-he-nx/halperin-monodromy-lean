module

public import ArbitraryMonodromy.FilteredHirschExact

@[expose] public section

/-! If the differential class of an odd generator is a non-zero-divisor,
then every class in the extension descends from the base. Together
with `single_kernel` and `single_injective` this computes its cohomology
as the graded quotient by that class. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l p q r : ℕ}

namespace Hirsch
variable (z : A.Z (n+1))

def Regular : Prop := ∀ i, Function.Injective (A.cup (n+1) i (A.toH (n+1) z))

lemma regular_cancel (reg : Regular z) (e : n+1+i=l) (b : A.Z i)
    (h : A.toH l (A.cycles (n+1) i l e z b) = 0) : A.toH i b = 0 := by
  subst l
  exact reg i (h.trans (map_zero _).symm)

lemma coefficient_cycle (a : A.obj i) (h : (E z).d i ((ι z).map i a) = 0) :
    A.d i a = 0 :=
  (single z).incl_injective _ (((ι z).map_d i a).trans (h.trans (map_zero _).symm))

lemma from_coefficient (x : (E z).Z i) (a : A.obj i) (h : x.val = (ι z).map i a) :
    ∃ c : A.H i, (ι z).mapH i c = (E z).toH i x := by
  have hc := (E z).closed_of_mem x
  rw [h] at hc
  exact ⟨A.toH i ⟨a,coefficient_cycle z a hc⟩,
    congrArg ((E z).toH i) (Subtype.ext h.symm)⟩

lemma from_primitive (x : (E z).Z (l+1)) (a : A.obj (l+1)) (u : (E z).obj l)
    (h : (E z).d l u + x.val = (ι z).map (l+1) a) :
    ∃ c : A.H (l+1), (ι z).mapH (l+1) c = (E z).toH (l+1) x := by
  have hc : (E z).d (l+1) ((ι z).map (l+1) a) = 0 := by
    rw [← h,map_add,(E z).dd,(E z).closed_of_mem,zero_add]
  refine ⟨A.toH (l+1) ⟨a,coefficient_cycle z _ hc⟩,?_⟩
  rw [(ι z).mapH_toH,← sub_eq_zero,← map_sub,(E z).zero_iff]
  exact ⟨u,eq_sub_iff_add_eq.mpr h⟩

lemma from_normal (hn : Odd n) (reg : Regular z) (e : n+i=l) (x : (E z).Z l)
    (a : A.obj l) (b : A.obj i) (h : x.val = (ι z).map l a + monomial z e b) :
    ∃ c : A.H l, (ι z).mapH l c = (E z).toH l x := by
  have hc := (E z).closed_of_mem x
  rw [h] at hc
  have he := d_components z hn e a b 0 (hc.trans (map_zero _).symm)
  let β : A.Z i := ⟨b,he.2⟩
  have hb : A.toH i β = 0 := by
    apply regular_cancel z reg (show n+1+i=l+1 by omega)
    rw [A.zero_iff]
    refine ⟨-a,?_⟩
    rw [map_neg]
    exact neg_eq_iff_add_eq_zero.mpr he.1
  cases i with
  | zero =>
    have h₀ : b = 0 := congrArg Subtype.val (A.zero_injective (hb.trans (map_zero _).symm))
    rw [h₀,map_zero,add_zero] at h
    exact from_coefficient z x a h
  | succ i =>
    obtain rfl : l = n+i+1 := by omega
    obtain ⟨u,hu⟩ := (A.zero_iff β).mp hb
    change A.d i u = b at hu
    refine from_primitive z x (a + A.mul (n+1) i (n+i+1) (by omega) z.val u)
      (monomial z (i:=i) rfl u) ?_
    rw [d_monomial z hn,hu,h,map_add]
    abel

end Hirsch

theorem single_surjective [CharZero k] (z : A.Z (n+1)) (hn : Odd n)
    (reg : ∀ i, Function.Injective (A.cup (n+1) i (A.toH (n+1) z))) (i : ℕ) :
    Function.Surjective ((single z).incl.mapH i) := by
  intro x
  obtain ⟨x,rfl⟩ := (single z).adjoin.onto i x
  by_cases hi : i < n
  · obtain ⟨a,ha⟩ := Hirsch.below z hn hi x.val
    exact Hirsch.from_coefficient z x a ha
  have e : n+(i-n)=i := by omega
  obtain ⟨a,b,h⟩ := Hirsch.decompose z hn e x.val
  exact Hirsch.from_normal z hn reg e x a b h

end Monodromy.PL.DGA
