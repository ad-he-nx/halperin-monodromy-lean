module

public import ArbitraryMonodromy.DescendGysin

@[expose] public section

/-! The two rank-one rows of a circle fibration with trivial loop
action on the cohomology of one fibre. -/

noncomputable section
namespace Monodromy.Singular.Fib.DiskLifting
open LocalSystems CategoryTheory Truncated
universe u v
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {π : C(Y,X)}
    [PathConnectedSpace X] (h : DiskLifting π) (b : X)

def Oriented (k : Type u) [Field k] (h : DiskLifting π) (b : X) : Prop :=
  ∀ (n : ℕ) (g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b)
    (u : H k (fibre π b) n), (h.serre.condition k).move g n u = u

lemma constant_transport (orient : Oriented k h b) (M : Model k (fibre π b) A)
    {x y : FundamentalGroupoid X} (f : x ⟶ y) (a : A) :
    (h.system b M).map f a = a := by
  let c := h.serre.condition k
  let B := M.extend π c b
  refine (B x).induction (fun z => (B.toFibre c).map f z = z) (map_zero _) ?_ ?_ a
  · intro n u
    have hu : c.move (path b y).inv n (c.move f n u) = c.move (path b x).inv n u := by
      have he := orient n ((path b x).hom ≫ f ≫ (path b y).inv) (c.move (path b x).inv n u)
      change c.move _ n _ = _ at he
      rwa [c.move_comp,c.move_comp,← c.move_comp (path b x).inv (path b x).hom,Iso.inv_hom_id,c.move_id] at he
    rw [B.map_embed c]
    unfold B Model.extend
    rw [M.pull_embed _ (c.move_cup _),M.pull_embed _ (c.move_cup _),hu]
  · intro z t hz ht
    rw [map_add,hz,ht]

abbrev J := Sphere.Idx.{u}

variable (M : Model k (fibre π b) (Sphere.Ring k))
    (ge : M.grade = piece (weight J.{u} 1) (ideal J.{u} k 2))

def circleBasis (ge : M.grade = piece (weight J.{u} 1) (ideal J.{u} k 2))
    (q : ℤ) (hq : q = 0 ∨ q = 1) (x : FundamentalGroupoid X) :
    k ≃ₗ[k] (h.system b M).grade x q :=
  (oneDim J.{u} k (p := 2) (d := 1) (i := q.toNat) (by omega) (by decide)).trans
    (LinearEquiv.ofEq _ _ (by
      rw [system,h.serre.system_grade,ge]
      unfold Truncated.component
      rw [show (↑(q.toNat * 1) : ℤ) = q by omega]))

lemma basis_value (q : ℤ) (hq : q = 0 ∨ q = 1) (x : FundamentalGroupoid X) (a : k) :
    (h.circleBasis b M ge q hq x a).val = a • (gen J.{u} k 2)^q.toNat := rfl

instance circleFinite (k : Type u) [Field k] : FiniteDimensional k (Sphere.Ring k) :=
  Powers.finite_dimensional k _

def orientedSequence (ge : M.grade = piece (weight J.{u} 1) (ideal J.{u} k 2))
    (orient : Oriented k h b) : Gysin k (Sphere.Ring k) π where
  F := h.system b M
  gr := (M.extend π (h.serre.condition k) b).graded _
  I := h.secondPage b M
  product := h.second_product b M _
  basis := h.circleBasis b M ge
  unit x := by rw [basis_value,one_smul,show Int.toNat 0 = 0 from rfl,pow_zero]
  fixed := by
    intro q hq x y f a
    apply Subtype.ext
    change (h.system b M).map f (h.circleBasis b M ge q hq x a).val = _
    rw [h.constant_transport b orient,basis_value,basis_value]
  zero := by
    intro q h0 h1 x
    rw [system,h.serre.system_grade,ge]
    cases q with
    | ofNat q =>
      change (q:ℤ) ≠ 0 at h0
      change (q:ℤ) ≠ 1 at h1
      exact vanish J.{u} k (p := 2) (d := 1) (m := q) (by intros; omega)
    | negSucc q => exact Hilbert.negative (positive _ (by decide)) _ (by omega)

end Monodromy.Singular.Fib.DiskLifting
