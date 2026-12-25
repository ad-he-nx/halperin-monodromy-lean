module

public import ArbitraryMonodromy.DescendDeckPeriod

@[expose] public section

/-! The kernel gained on removing a period consists of products with
its dual character. The proof compares primitives before and after the
period change, so it requires no multiplicative choice of representatives. -/

noncomputable section
namespace Monodromy.Singular.Deck

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X}
    {U : Subgroup (G b)} {a : G b} {n : ℕ}

structure Descent (U : Subgroup (G b)) : Prop where
  onto : ∀ {i} (x : W b i), Invt U x → d b i x = 0 →
    ∃ z : Scalar.Z ℚ X i, Bd U (x - copy b i z.val)
  ker : ∀ {i} (z : Scalar.Z ℚ X (i+1)), Bd U (copy b (i+1) z.val) →
    Scalar.cls z ∈ products X i

omit [PathConnectedSpace X] in
lemma invt_top_copy {x : W b n} (hx : Invt ⊤ x) :
    ∃ z : Scalar.co ℚ X n, x = copy b n z :=
  ⟨fun s => x (s,1),funext fun _ => hx.top _ _⟩

lemma all_descent (b : X) : Descent (⊤ : Subgroup (G b)) where
  onto x hx hd := by
    obtain ⟨z,rfl⟩ := invt_top_copy hx
    rw [copy_d] at hd
    have hz : Scalar.d z = 0 := copy_injective b _ (hd.trans (map_zero _).symm)
    refine ⟨⟨z,hz⟩,?_⟩
    change Bd ⊤ (copy _ _ z - copy _ _ z)
    rw [sub_self]
    exact bd_zero _
  ker z hz := by
    obtain ⟨t,ht,he⟩ := hz
    obtain ⟨y,rfl⟩ := invt_top_copy ht
    rw [copy_d] at he
    rw [(Scalar.zero_iff z).mpr ⟨y,copy_injective _ _ he⟩]
    exact Submodule.zero_mem _

lemma Coordinate.primitive_invt (c : Coordinate U a) (z : Scalar.Z ℚ X n) :
    Invt U (primitive c.φ z) := by
  intro g hg
  rw [←sub_eq_zero,← Δ_val,Δ_primitive,c.sub g hg,zero_smul]

variable (hm : Mobile b) (c : Coordinate U a) (h : Descent (adjoin U a))

include hm c h

lemma remove_onto (x : W b n) (hx : Invt U x) (hd : d b n x = 0) :
    ∃ z : Scalar.Z ℚ X n, Bd U (x-copy b n z.val) := by
  obtain ⟨y,hy,dy,hxy⟩ := c.represent hm hx hd
  obtain ⟨z,hz⟩ := h.onto y hy dy
  exact ⟨z,hxy.chain (hz.lower (le_adjoin _ _))⟩

lemma remove_kernel (z : Scalar.Z ℚ X (n+1)) (hz : Bd U (copy b (n+1) z.val)) :
    Scalar.cls z ∈ products X n := by
  obtain ⟨t,ht,et⟩ := hz
  have hd : d b n (Δ a n t) = 0 := by
    rw [←Δ_d,et,Δ_val,show T a _ (copy b (n+1) z.val) = copy b (n+1) z.val from rfl,sub_self]
  obtain ⟨y,hy⟩ := remove_onto hm c h _ (ht.delta hm a) hd
  have hz : Bd U (Δ a n (t - primitive c.φ y)) := by
    rw [map_sub,Δ_primitive,c.at_new,one_smul]
    exact hy
  obtain ⟨r,hr,er⟩ := c.adjust hm (ht.sub (c.primitive_invt y)) hz
  rw [map_sub,d_primitive,et] at er
  have hk := h.ker (z-timesCharacter c.φ y) ⟨r,hr,er⟩
  rw [map_sub] at hk
  exact (Submodule.sub_mem_iff_left _ (timesCharacter_mem c.φ y)).mp hk

theorem remove : Descent U where
  onto _ := remove_onto hm c h _
  ker _ := remove_kernel hm c h _

end Monodromy.Singular.Deck
