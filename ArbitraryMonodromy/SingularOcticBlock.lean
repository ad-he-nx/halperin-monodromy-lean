module

public import ArbitraryMonodromy.SingularOcticAxis

@[expose] public section

/-! The invariant cubical stratification. The open cubes are permuted
by the signed rotation, which acts freely on all positive-dimensional
labels. Thus no open cube acquires internal identifications. -/

noncomputable section
namespace Monodromy.Singular.Octic.Cube
open MappingTorus Set

abbrev Block := Fin 4 → Label

def code (x : T) : Block := fun i => tag (x i)
def turn (l : Block) : Block := ![l 1,l 2,l 3,flip (l 0)]

def axes (l : Block) : Finset (Fin 4) := Finset.univ.filter fun i => active (l i)
def degree (l : Block) := (axes l).card

lemma axis (l : Block) (i : Fin 4) : i ∈ axes l ↔ active (l i) := by simp [axes]

lemma rotate (x : T) : code (rot x) = turn (code x) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact tag_neg _

lemma turns (n : ℕ) (x : T) : code ((rot^n) x) = turn^[n] (code x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Homeomorph.mul_apply,rotate,ih,Function.iterate_succ_apply']

lemma turn_degree (l : Block) : degree (turn l) = degree l := by
  simp only [degree,axes,Finset.card_filter,Fin.sum_univ_four]
  simp [turn,flip_active]
  rw [add_comm _ (if active (l 0) then 1 else 0),← add_assoc,← add_assoc]
  rfl

lemma degree_powers (n : ℕ) (x : T) : degree (code ((rot^n) x)) = degree (code x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',Homeomorph.mul_apply,rotate,turn_degree,ih]

lemma turn_fixed {n : ℕ} (hn : 0 < n) (hn' : n < 8) {x : T}
    (h : code ((rot^n) x) = code x) (i : Fin 4) : active (code x i) = false := by
  have ex : ∀ i : Fin 8, i.val ≠ 0 → ∃ r m : Fin 8, i.val*r.val = 4+8*m.val := by decide
  obtain ⟨r,m,he⟩ := ex ⟨n,hn'⟩ hn.ne'
  change n * r.val = 4 + 8*m.val at he
  rw [turns] at h
  have e := Function.iterate_fixed h r.val
  rw [← Function.iterate_mul,← turns,he,pow_add,pow_mul,rot_eight,one_pow,mul_one,
    rot_four] at e
  exact flip_fixed ((tag_neg _).symm.trans (congrFun e i))

lemma injective {x y : T} (h : q x = q y) (e : code x = code y) : x = y := by
  obtain ⟨n,hn,rfl⟩ := q_eq.mp h
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · rw [pow_zero]
    rfl
  ext i
  have hi := turn_fixed hp hn e.symm i
  have he : tag (x i) = tag ((rot^n) x i) := congrFun e i
  exact (at_read (x i)).symm.trans ((inactive hi _ _).trans
    ((congrArg (fun l => atAxis l _) he).trans (at_read _)))

def stratum (l : Block) : Set X := q '' {x | code x = l}

lemma move {l m : Block} {x : X} (hl : x ∈ stratum l) (hm : x ∈ stratum m) :
    stratum l ⊆ stratum m := by
  obtain ⟨u,hu,rfl⟩ := hl
  obtain ⟨v,hv,he⟩ := hm
  obtain ⟨n,hn,rfl⟩ := q_eq.mp he.symm
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨(rot^n) w,?_,(q_eq.mpr ⟨n,hn,rfl⟩).symm⟩
  change code w = l at hw
  change code u = l at hu
  change code ((rot^n) w) = m
  rw [turns,hw,← hu,← turns]
  exact hv

lemma partition (l m : Block) (x : X) (hl : x ∈ stratum l) (hm : x ∈ stratum m) :
    stratum l = stratum m := Set.Subset.antisymm (move hl hm) (move hm hl)

lemma union (x : X) : ∃ l, x ∈ stratum l := by
  obtain ⟨y,rfl⟩ := quotient_map.surjective x
  exact ⟨code y,y,rfl,rfl⟩

def dim : X → ℕ :=
  Quotient.lift (fun t => degree (code t)) (by
    intro x y h
    obtain ⟨n,_,rfl⟩ := q_eq.mp (show q x = q y from Quotient.sound h)
    exact (degree_powers n x).symm)

lemma dim_mem (l : Block) (x : X) (hx : x ∈ stratum l) : dim x = degree l := by
  obtain ⟨t,ht,rfl⟩ := hx
  exact congrArg degree ht

end Monodromy.Singular.Octic.Cube
