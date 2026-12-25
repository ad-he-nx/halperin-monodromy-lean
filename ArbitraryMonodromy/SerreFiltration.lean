module

public import ArbitraryMonodromy.ProjectionDimension

@[expose] public section

/-! The Serre filtration on singular cochains over the total space.
For a map π : Y → X, a cochain lies in Fᵖ if it vanishes on all simplices
whose projection factors through a simplex of dimension less than p. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable (π : ContinuousMap Y X) {L M N : System k Y} {p q : ℤ}

def filtration (p : ℤ) (n : ℕ) (L : System k Y) : Submodule k (Cochains L n) where
  carrier := {x | ∀ (σ : Simplex Y n) (m : ℕ), (m : ℤ) < p → Factors (π.comp σ) m → x σ = 0}
  add_mem' hx hy := fun σ m lt h => by rw [Pi.add_apply,hx σ m lt h,hy σ m lt h,add_zero]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' r _ hx := fun σ m lt h => by rw [Pi.smul_apply,hx σ m lt h,smul_zero]

lemma filt_mono (h : p ≤ q) : filtration π q n L ≤ filtration π p n L :=
  fun _ hx σ m lt => hx σ m (lt.trans_le h)

lemma filt_full (h : p ≤ 0) : filtration π p n L = ⊤ := by
  apply top_unique
  intro x _ σ m lt
  omega

lemma filt_zero (h : (n : ℤ) < p) : filtration π p n L = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  exact funext fun σ => hx σ n h (Factors.self _)

lemma filt_map (f : L ⟶ M) {x : Cochains L n} (hx : x ∈ filtration π p n L) :
    change f n x ∈ filtration π p n M := by
  intro σ m lt h
  change (f.app _).hom (x σ) = 0
  rw [hx σ m lt h,map_zero]

lemma filt_pull (f : Fin (a+1) →o Fin (n+1)) {x : Cochains L a}
    (hx : x ∈ filtration π p a L) : pull L f x ∈ filtration π p n L := by
  intro σ m lt h
  change (L.map (edge σ (onDelta f (first a)) (first n))).hom (x (σ.comp (onDelta f))) = 0
  rw [hx (σ.comp (onDelta f)) m lt (h.face f),map_zero]

lemma filt_d {x : Cochains L n} (hx : x ∈ filtration π p n L) :
    (data k Y).d n L x ∈ filtration π p (n+1) L := by
  have h : (data k Y).d n L x = ∑ i ∈ Finset.range (n+2), (-1 : k)^i • pull L (SimplexData.omitAt n i) x :=
    (data k Y).d_apply n L x
  erw [h]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (filt_pull π _ hx)

lemma filt_cup (c : Pair L M N) (e : a+b=t) {x : Cochains L a} {y : Cochains M b}
    (hx : x ∈ filtration π p a L) (hy : y ∈ filtration π q b M) :
    (data k Y).cup c a b t e x y ∈ filtration π (p+q) t N := by
  intro σ m lt h
  obtain ⟨r,s,eq,hr,hs⟩ := h.split e
  change c.bil _ ((pull L (SimplexData.front e) x) σ) ((pull M (SimplexData.back e) y) σ) = 0
  by_cases left : (r : ℤ) < p
  · have hz := hx (σ.comp (onDelta (SimplexData.front e))) r left hr
    simp only [pull,restrict,LinearMap.coe_mk,AddHom.coe_mk,hz,map_zero,LinearMap.zero_apply]
  · have right : (s : ℤ) < q := by omega
    have hz := hy (σ.comp (onDelta (SimplexData.back e))) s right hs
    simp only [pull,restrict,LinearMap.coe_mk,AddHom.coe_mk,hz,map_zero]

end Monodromy.Singular
