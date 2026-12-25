module

public import ArbitraryMonodromy.DescendDeckPrism
public import ArbitraryMonodromy.DescendDeckCup
public import ArbitraryMonodromy.DescendInfinite

@[expose] public section

/-! Adding an independent period to a subgroup. The translation
difference is onto on cochains and zero on cohomology. Its kernel is
exactly the cochains invariant under the enlarged subgroup. -/

noncomputable section
namespace Monodromy.Singular.Deck
open LoopOps
variable {X : Type} [TopologicalSpace X] {b : X} {n : ℕ}
    (hm : Mobile b) {U : Subgroup (G b)} {a : G b} {x : W b n}

def stabilizer (x : W b n) : Subgroup (G b) where
  carrier := {g | T g n x = x}
  one_mem' := T_one x
  mul_mem' {g h} hg hh := by
    change T g n x = x at hg
    change T h n x = x at hh
    change T (g*h) n x = x
    rw [← T_mul,hh,hg]
  inv_mem' {g} hg := by
    change T g n x = x at hg
    change T g⁻¹ n x = x
    exact (congrArg (T g⁻¹ n) hg).symm.trans (by rw [T_mul,inv_mul_cancel,T_one])

def adjoin (U : Subgroup (G b)) (a : G b) := U ⊔ Subgroup.zpowers a

lemma le_adjoin (U : Subgroup (G b)) (a : G b) : U ≤ adjoin U a := le_sup_left

lemma mem_adjoin (U : Subgroup (G b)) (a : G b) : a ∈ adjoin U a :=
  (show Subgroup.zpowers a ≤ adjoin U a from le_sup_right) (Subgroup.mem_zpowers a)

lemma invt_adjoin : Invt (adjoin U a) x ↔ Invt U x ∧ Δ a n x = 0 := by
  change adjoin U a ≤ stabilizer x ↔ U ≤ stabilizer x ∧ _
  rw [adjoin,sup_le_iff,Subgroup.zpowers_le,Δ_val,sub_eq_zero]
  rfl

lemma Invt.coset (hx : Invt U x) (s : Simplex X n) (g t : G b)
    (e : (g : G b ⧸ U) = (t : G b ⧸ U)) : x (s,g) = x (s,t) := by
  have h := hx _ (QuotientGroup.eq.mp e)
  simpa only [T_apply,mul_inv_cancel_left] using (congrFun h (s,g)).symm

lemma Mobile.normal (hm : Mobile b) (U : Subgroup (G b)) : U.Normal where
  conj_mem n hn g := by rw [hm.comm g,mul_inv_cancel_right]; exact hn

lemma Mobile.qcomm [U.Normal] (hm : Mobile b) (g h : G b ⧸ U) : g*h = h*g := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective h
  exact congrArg (QuotientGroup.mk (s := U)) (hm.comm g h)

/-- A rational character separating the new period from the old subgroup. -/
structure Coordinate (U : Subgroup (G b)) (a : G b) where
  φ : Scalar.Functional ℚ b
  sub : ∀ g ∈ U, φ (Additive.ofMul g) = 0
  at_new : φ (Additive.ofMul a) = 1

namespace Coordinate
variable (c : Coordinate U a)

include c in
lemma independent (i : ℤ) (hi : a^i ∈ U) : i = 0 := by
  have h : c.φ (i • Additive.ofMul a) = 0 := c.sub _ hi
  rw [map_zsmul,c.at_new,zsmul_eq_mul,mul_one] at h
  exact_mod_cast h

include c hm

lemma solve (hx : Invt U x) : ∃ y, Invt U y ∧ Δ a n y = x := by
  have := hm.normal U
  let q := QuotientGroup.mk' U
  have he (g : G b) : q g = 1 ↔ g ∈ U := QuotientGroup.eq_one_iff _
  let R : InfiniteShift (G b ⧸ U) := ⟨q a,by
    intro i j e
    apply sub_eq_zero.mp
    apply c.independent
    dsimp only at e
    rw [←he,map_zpow,zpow_sub,e,mul_inv_cancel],hm.qcomm⟩
  let p := Function.surjInv (show Function.Surjective q from QuotientGroup.mk_surjective)
  have ep (i : G b ⧸ U) : q (p i) = i := Function.surjInv_eq _ _
  choose u hu using fun s : Simplex X n => R.solve (fun i => x (s,p i))
  refine ⟨fun s => u s.1 (q s.2),fun g hg => ?_,?_⟩
  · funext ⟨s,t⟩
    rw [T_apply]
    exact congrArg (u s) (show q (t*g) = q t by rw [map_mul,(he g).mpr hg,mul_one])
  · funext ⟨s,g⟩
    rw [Δ_val,Pi.sub_apply,T_apply]
    change u s (q (g*a)) - u s (q g) = x (s,g)
    rw [hm.comm g a,map_mul,hu]
    exact hx.coset _ _ _ (ep _)

variable [PathConnectedSpace X]

lemma adjust (hx : Invt U x) (hz : Bd U (Δ a n x)) :
    ∃ y, Invt (adjoin U a) y ∧ d b n y = d b n x := by
  cases n with
  | zero => exact ⟨x,invt_adjoin.mpr ⟨hx,hz⟩,rfl⟩
  | succ n =>
    obtain ⟨z,hz,e⟩ := hz
    obtain ⟨t,ht,rfl⟩ := c.solve hm hz
    refine ⟨x-d b n t,invt_adjoin.mpr ⟨hx.sub ht.diff,?_⟩,?_⟩
    · rw [map_sub,Δ_d,e,sub_self]
    · rw [map_sub,dd,sub_zero]

lemma represent (hx : Invt U x) (hd : d b n x = 0) :
    ∃ y, Invt (adjoin U a) y ∧ d b n y = 0 ∧ Bd U (x-y) := by
  have hz := delta_boundary hm a hx hd
  cases n with
  | zero => exact ⟨x,invt_adjoin.mpr ⟨hx,hz⟩,hd,sub_self x⟩
  | succ n =>
    obtain ⟨z,hz,e⟩ := hz
    obtain ⟨t,ht,rfl⟩ := c.solve hm hz
    refine ⟨x-d b n t,invt_adjoin.mpr ⟨hx.sub ht.diff,?_⟩,?_,?_⟩
    · rw [map_sub,Δ_d,e,sub_self]
    · rw [map_sub,hd,dd,sub_zero]
    · rw [sub_sub_cancel]
      exact Bd.coboundary ht

end Coordinate
end Monodromy.Singular.Deck
