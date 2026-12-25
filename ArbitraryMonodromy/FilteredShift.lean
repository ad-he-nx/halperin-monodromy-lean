module

public import ArbitraryMonodromy.FilteredFirstFace

@[expose] public section

/-! Cup product with the fundamental class identifies absolute lift
cohomology in degree q with cohomology relative to the boundary in
degree p+q, provided restrictions to faces are cohomology isomorphisms.
These statements give the two directions on representatives. -/

noncomputable section
namespace Monodromy.Singular.Lift
open LocalSystems LocalSystems.SimplexData CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {π : ContinuousMap Y X}
    {p n m q i : ℕ} {s : Simplex X p} {V : ModuleCat.{u} k}

theorem baseCup_inj (h : FaceIso π V) (e : p+q=n)
    {x : Lift π s q → V} (hx : d π s V q x = 0) :
    RelExact (baseCup π s V e x) ↔ (D k π s).toH q (constant Unit V) ⟨x,hx⟩ = 0 := by
  induction p generalizing n with
  | zero =>
    have eq : n = q := by omega
    cases eq
    rw [baseCup_zero]
    exact exact_at_zero hx
  | succ p ih =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨p+q,by omega⟩
    have eq : p+q=m := by omega
    rw [← d_first_faceCup eq hx,h.connecting (faceCup_tail eq x),first_faceCup]
    exact (ih eq (sub_closed hx 0)).trans (h.detect (Nat.zero_le _) hx)

theorem baseCup_surj (h : FaceIso π V) (e : p+q=n)
    {z : Lift π s n → V} (hz : RelClosed z) :
    ∃ x : Lift π s q → V, d π s V q x = 0 ∧ RelExact (z - baseCup π s V e x) := by
  induction p generalizing n with
  | zero =>
    have eq : n = q := by omega
    cases eq
    refine ⟨z,hz.2,?_⟩
    rw [baseCup_zero,sub_self]
    exact relExact_zero _ _ _ _
  | succ p ih =>
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨p+q,by omega⟩
    have eq : p+q=m := by omega
    obtain ⟨y,hy,rfl⟩ := h.primitive hz
    obtain ⟨a,ha,he⟩ := ih eq (first_closed hy hz.1)
    obtain ⟨x,hx,hxa⟩ := h.lift_closed s (Nat.zero_le _) a ha
    refine ⟨x,hx,?_⟩
    rw [← d_first_faceCup eq hx,← map_sub,h.connecting (hy.sub (faceCup_tail eq x)),
      map_sub,first_faceCup,hxa]
    exact he

theorem relative_low (lt : n < p) {z : Lift π s n → V} (hz : Relative z) :
    z = 0 := by
  funext a
  apply hz
  intro he
  have hc := Fintype.card_le_of_surjective a.θ he
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  omega

end Monodromy.Singular.Lift
