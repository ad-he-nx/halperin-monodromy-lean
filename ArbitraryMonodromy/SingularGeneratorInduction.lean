module

public import ArbitraryMonodromy.SingularGenerators

@[expose] public section

/-! Universal property and low degrees of a free generator extension. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {A : DGA k} {n i j l : ℕ}

namespace Generators
variable (G : Generators A n)

theorem induction (P : ∀ i, G.adjoin.obj i → Prop)
    (base : ∀ i x, P i (G.incl.map i x))
    (gen : ∀ v, P n (G.generator v))
    (add : ∀ i x y, P i x → P i y → P i (x+y))
    (smul : ∀ i (c : k) x, P i x → P i (c • x))
    (mul : ∀ i j l e x y, P i x → P j y → P l (G.adjoin.mul i j l e x y))
    (i : ℕ) (x : G.adjoin.obj i) : P i x := by
  have h : ∀ j (y : G.Term j), P j (cls y) := by
    intro j y
    induction y with
    | coeff a => exact base _ a
    | gen v => exact gen v
    | add x y hx hy =>
      have e : (cls (.add x y) : G.Obj _) = cls x + cls y :=
        ext fun t => by rw [ev_add]; rfl
      rw [e]
      exact add _ _ _ hx hy
    | scale c x hx =>
      have e : (cls (.scale c x) : G.Obj _) = c • cls x :=
        ext fun t => by rw [ev_smul]; rfl
      rw [e]
      exact smul _ _ _ hx
    | prod e x y hx hy =>
      have he : (cls (.prod e x y) : G.Obj _) = prod _ _ _ e (cls x) (cls y) :=
        ext fun t => by rw [ev_prod]; rfl
      rw [he]
      exact mul _ _ _ e _ _ hx hy
  exact Quotient.inductionOn (x : G.Obj i) (h i)

variable {G}

theorem Test.unique (t : G.Test) (f : G.adjoin.Hom t.T)
    (base : ∀ i x, f.map i (G.incl.map i x) = t.base.map i x)
    (gen : ∀ v, f.map n (G.generator v) = t.image v) (i : ℕ) (x : G.adjoin.obj i) :
    f.map i x = t.lift.map i x := by
  induction i,x using G.induction with
  | base i x => exact base i x
  | gen v => exact gen v
  | add i x y hx hy => rw [map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,hx]
  | mul i j l e x y hx hy => rw [f.map_mul,t.lift.map_mul,hx,hy]

end Generators

/-- Connectivity used by the construction of simply connected minimal models. -/
structure Reduced (A : DGA k) : Prop where
  degreeZero (x : A.obj 0) : ∃ c : k, x = c • A.unit
  degreeOne (x : A.obj 1) : x = 0

namespace Generators
variable (G : Generators A n)

def low (i : ℕ) : Submodule k (G.adjoin.obj i) :=
  if e : i = n then
    e.symm ▸ (LinearMap.range (G.incl.map n) ⊔ LinearMap.range G.generator :
      Submodule k (G.adjoin.obj n))
  else LinearMap.range (G.incl.map i)

lemma low_eq (h : i ≠ n) : G.low i = LinearMap.range (G.incl.map i) :=
  dite_eq_right h

lemma incl_mem (x : A.obj i) : G.incl.map i x ∈ G.low i := by
  by_cases e : i = n
  · subst i
    simp only [low]
    exact Submodule.mem_sup_left (LinearMap.mem_range_self _ x)
  rw [G.low_eq e]
  exact LinearMap.mem_range_self _ x

lemma low_zero (h : A.Reduced) (hn : 1 < n) {x : G.adjoin.obj 0} (hx : x ∈ G.low 0) :
    ∃ c : k, x = c • G.adjoin.unit := by
  rw [G.low_eq (by omega)] at hx
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := h.degreeZero a
  exact ⟨c,by rw [map_smul,G.incl.map_unit]⟩

lemma low_one (h : A.Reduced) (hn : 1 < n) {x : G.adjoin.obj 1} (hx : x ∈ G.low 1) :
    x = 0 := by
  rw [G.low_eq (by omega)] at hx
  obtain ⟨a,rfl⟩ := hx
  rw [h.degreeOne a,map_zero]

lemma low_mul (h : A.Reduced) (hn : 1 < n) (e : i+j=l) (hl : l ≤ n+1)
    {x : G.adjoin.obj i} {y : G.adjoin.obj j} (hx : x ∈ G.low i) (hy : y ∈ G.low j) :
    G.adjoin.mul i j l e x y ∈ G.low l := by
  by_cases hi : i = 0
  · have el : l = j := by omega
    subst i l
    obtain ⟨c,rfl⟩ := G.low_zero h hn hx
    rw [LinearMap.map_smul₂,G.adjoin.one_mul]
    exact Submodule.smul_mem _ _ hy
  by_cases hj : j = 0
  · have el : l = i := by omega
    subst j l
    obtain ⟨c,rfl⟩ := G.low_zero h hn hy
    rw [map_smul,G.adjoin.mul_one]
    exact Submodule.smul_mem _ _ hx
  by_cases hi' : i = 1
  · subst i
    rw [G.low_one h hn hx,LinearMap.map_zero₂]
    exact Submodule.zero_mem _
  by_cases hj' : j = 1
  · subst j
    rw [G.low_one h hn hy,map_zero]
    exact Submodule.zero_mem _
  rw [G.low_eq (by omega)] at hx hy
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rw [← G.incl.map_mul]
  exact G.incl_mem _

lemma low_span (h : A.Reduced) (hn : 1 < n) (i : ℕ) (x : G.adjoin.obj i)
    (hi : i ≤ n+1) : x ∈ G.low i := by
  induction i,x using G.induction with
  | base i x => exact G.incl_mem _
  | gen v =>
    simp only [low]
    exact Submodule.mem_sup_right (LinearMap.mem_range_self _ v)
  | add i x y hx hy => exact Submodule.add_mem _ (hx hi) (hy hi)
  | smul i c x hx => exact Submodule.smul_mem _ c (hx hi)
  | mul i j l e x y hx hy => exact G.low_mul h hn e hi (hx (by omega)) (hy (by omega))

theorem below (h : A.Reduced) (hn : 1 < n) (hi : i < n) :
    Function.Surjective (G.incl.map i) := by
  intro x
  have hx := G.low_span h hn i x (by omega)
  rw [G.low_eq hi.ne] at hx
  exact hx

theorem at_degree (h : A.Reduced) (hn : 1 < n) (x : G.adjoin.obj n) :
    ∃ a v, G.incl.map n a + G.generator v = x := by
  have hx := G.low_span h hn n x (by omega)
  simp only [low] at hx
  change x ∈ (LinearMap.range (G.incl.map n) ⊔ LinearMap.range G.generator : Submodule k (G.adjoin.obj n)) at hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨_,⟨a,rfl⟩,_,⟨v,rfl⟩,he⟩ := hx
  exact ⟨a,v,he⟩

theorem above (h : A.Reduced) (hn : 1 < n) :
    Function.Surjective (G.incl.map (n+1)) := by
  intro x
  have hx := G.low_span h hn (n+1) x le_rfl
  rw [G.low_eq (by omega)] at hx
  exact hx

theorem reduced (h : A.Reduced) (hn : 1 < n) : G.adjoin.Reduced where
  degreeZero x := G.low_zero h hn (G.low_span h hn _ x (by omega))
  degreeOne x := G.low_one h hn (G.low_span h hn _ x (by omega))

end Generators
end Monodromy.PL.DGA
