module

public import ArbitraryMonodromy.Contraction
public import ArbitraryMonodromy.Universal

@[expose] public section

/-!
The degree −2 splitting in §6, the remaining degree −4 splitting, and the
conditional page theorem for the cyclic action. Only detecting components
of the target of the defect are needed.
-/

noncomputable section
namespace Monodromy.Pell
open CategoryTheory

abbrev E₂ := V × V
abbrev B₂ := Bil V × (V →ₗ[ℚ] ℚ)
def domain : Representation ℚ Z E₂ := ρ.prod ρ
def codomain : Representation ℚ Z B₂ :=
  (ρ.linHom (ρ.linHom ρ)).prod (ρ.linHom trivial)

/-- Coordinates (u,v) stand for T(x) = Q(u,x) and T(t) = v.
The two outputs below are the V×V and V×⟨t⟩ components. -/
def post : E₂ →ₗ[ℚ] B₂ where
  toFun t := (Q.compr₂ ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight t.2), 0)
  map_add' a b := by
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      exact smul_add (Q x y) _ _
    · exact (add_zero _).symm
  map_smul' c a := by
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      exact smul_comm (Q x y) c a.2
    · exact (smul_zero c).symm

def left : E₂ →ₗ[ℚ] B₂ where
  toFun t := ((Q t.1).smulRight (LinearMap.id : V →ₗ[ℚ] V), Q t.1)
  map_add' a b := by
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change Q (a.1 + b.1) x • y = Q a.1 x • y + Q b.1 x • y
      rw [map_add, LinearMap.add_apply, add_smul]
    · exact map_add Q _ _
  map_smul' c a := by
    apply Prod.ext
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change Q (c • a.1) x • y = c • Q a.1 x • y
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    · exact map_smul Q _ _

def right : E₂ →ₗ[ℚ] B₂ where
  toFun t := ((left t).1.flip, Q t.2)
  map_add' a b := by
    apply Prod.ext
    · simp [map_add]; rfl
    · exact map_add Q _ _
  map_smul' c a := by
    apply Prod.ext
    · simp [map_smul]; rfl
    · exact map_smul Q _ _

lemma post_eqv (a : Z) (t : E₂) : post (domain a t) = codomain a (post t) := by
  apply Prod.ext
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change Q x y • ρ a t.2 = ρ a (Q (ρ a⁻¹ x) (ρ a⁻¹ y) • t.2)
    rw [isometry, map_smul]
  · change 0 = (ρ.linHom trivial) a 0
    rw [map_zero]

lemma left_eqv (a : Z) (t : E₂) : left (domain a t) = codomain a (left t) := by
  apply Prod.ext
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change Q (ρ a t.1) x • y = ρ a (Q t.1 (ρ a⁻¹ x) • ρ a⁻¹ y)
    rw [map_smul, Representation.self_inv_apply, move_Q]
  · apply LinearMap.ext; intro x
    exact move_Q a t.1 x

lemma right_eqv (a : Z) (t : E₂) : right (domain a t) = codomain a (right t) := by
  apply Prod.ext
  · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
    change Q (ρ a t.1) y • x = ρ a (Q t.1 (ρ a⁻¹ y) • ρ a⁻¹ x)
    rw [map_smul, Representation.self_inv_apply, move_Q]
  · apply LinearMap.ext; intro x
    exact move_Q a t.2 x

def two : LeibnizData.{0,0,0} ℚ Z :=
  LeibnizData.mkLinear (X := E₂) (Y := B₂) domain codomain post left right
    post_eqv left_eqv right_eqv

def defect (t : E₂) : B₂ := post t - left t - right t

lemma defect_vv (u v x y : V) :
    (defect (u, v)).1 x y = Q x y • v - Q u x • y - Q u y • x := rfl

lemma defect_mixed (u v x : V) :
    (defect (u, v)).2 x = -Q u x - Q x v := by
  change (0 : ℚ) - Q u x - Q v x = _
  rw [zero_sub, symm v x]

lemma contraction_defect (u v : V) :
    contract (defect (u, v)).1 = (2 : ℚ) • v - (2 : ℚ) • u := by
  rw [contract_apply, defect_vv, defect_vv]
  ext <;> simp [e, f, q_apply] <;> ring

lemma sharp_defect (u v : V) : sharp (defect (u, v)).2 = -u - v := by
  change sharp (0 - Q u - Q v) = _
  rw [map_sub, map_sub, map_zero, sharp_Q, sharp_Q, zero_sub]

/-- Recover u and v from c and s as in §6. -/
def recover : B₂ →ₗ[ℚ] E₂ where
  toFun D := ((-1/4 : ℚ) • contract D.1 - (1/2 : ℚ) • sharp D.2,
    (1/4 : ℚ) • contract D.1 - (1/2 : ℚ) • sharp D.2)
  map_add' D F := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> module
  map_smul' c D := by
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply] <;> module

theorem recover_defect (t : E₂) : recover (defect t) = t := by
  obtain ⟨u, v⟩ := t
  simp only [recover, LinearMap.coe_mk, AddHom.coe_mk, contraction_defect, sharp_defect]
  apply Prod.ext <;> dsimp <;> module

theorem recover_equivariant (a : Z) (D : B₂) :
    recover (codomain a D) = domain a (recover D) := by
  let c := ρ.linHom (ρ.linHom ρ) a D.1
  let l := ρ.linHom trivial a D.2
  change ((-1/4 : ℚ) • contract c - (1/2 : ℚ) • sharp l,
    (1/4 : ℚ) • contract c - (1/2 : ℚ) • sharp l) =
    (ρ a ((-1/4 : ℚ) • contract D.1 - (1/2 : ℚ) • sharp D.2),
      ρ a ((1/4 : ℚ) • contract D.1 - (1/2 : ℚ) • sharp D.2))
  simp only [c, l, contract_equivariant, sharp_equivariant, map_sub, map_smul]

theorem split_two : IsSplitMono two.defect :=
  split_of_linear two.defect recover recover_defect recover_equivariant

/-- At shift −4 only T(t) can survive. On V×V the defect is T(t) times Q. -/
def timesQ : ℚ →ₗ[ℚ] Bil ℚ := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight Q

def scalarAction : Representation ℚ Z (Bil ℚ) := ρ.linHom (ρ.linHom trivial)

lemma timesQ_eqv (a : Z) (r : ℚ) : timesQ (trivial a r) = scalarAction a (timesQ r) := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  change r * Q x y = r * Q (ρ a⁻¹ x) (ρ a⁻¹ y)
  rw [isometry]

def four : LeibnizData.{0,0,0} ℚ Z :=
  LeibnizData.mkLinear (X := ℚ) (Y := Bil ℚ) trivial scalarAction timesQ 0 0
    timesQ_eqv (by simp) (by simp)

theorem split_four : IsSplitMono four.defect := by
  let π := (1/2 : ℚ) • (contract : Bil ℚ →ₗ[ℚ] ℚ)
  apply split_of_linear four.defect π
  · intro r
    change π (timesQ r - 0 - 0) = (r : ℚ)
    have hQ : contract Q = 2 := by norm_num [contract_apply, q_apply, e, f]
    change ℚ at r
    rw [sub_zero, sub_zero, show timesQ r = r • Q from rfl, map_smul]
    simp [π, hQ]
  · intro a D
    change Bil ℚ at D
    change (1/2 : ℚ) • contract (ρ.linHom (ρ.linHom trivial) a D) =
      (1/2 : ℚ) • contract D
    rw [contract_equivariant]
    rfl

/-- The other positive even shifts have zero source. -/
def empty : LeibnizData.{0,0,0} ℚ Z where
  E := Rep.of (Representation.trivial ℚ Z PUnit)
  B := Rep.of (Representation.trivial ℚ Z PUnit)
  post := 0
  left := 0
  right := 0

def diagram (s : ℤ) := if s = 2 then two else if s = 4 then four else empty

theorem split_all (s : ℤ) : IsSplitMono (diagram s).defect := by
  by_cases h : s = 2
  · rw [show diagram s = two by simp [diagram, h]]
    exact split_two
  by_cases h' : s = 4
  · rw [show diagram s = four by simp [diagram, h']]
    exact split_four
  rw [show diagram s = empty by simp [diagram, h, h']]
  apply split_of_linear _ 0
  · intro x
    change PUnit at x
    exact Subsingleton.elim (α := PUnit) _ _
  · simp

/-- Specialization of the simultaneous collapse argument to this algebraic
example. HiltonExample applies the construction to an actual mapping torus. -/
theorem example_collapse {C : Type*} {E : Pages.Family ℚ C}
    (support : Pages.EvenRows E) (pairs : Pages.HasPairings E diagram) :
    Pages.Collapse E :=
  Pages.collapse support pairs (fun s _ _ => split_all s)

end Monodromy.Pell
