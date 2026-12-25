module

public import ArbitraryMonodromy.SingularInterval

@[expose] public section

/-! Fibre cohomology and cup product as a local system on the base. -/

noncomputable section
namespace Monodromy.Singular.Fib.Condition
open Monodromy.LocalSystems CategoryTheory
universe u v r
variable {k : Type u} [Field k] {E : Type r} [TopologicalSpace E]
    {X : Type v} [TopologicalSpace X] {π : C(E,X)}
    (h : Condition k π) {a b c : FundamentalGroupoid X} {n : ℕ}

def move (f : a ⟶ b) (n : ℕ) :
    H k (fibre π a.as) n ≃ₗ[k] H k (fibre π b.as) n :=
  Quotient.lift (s := Path.Homotopic.setoid a.as b.as)
    (fun p => h.transport p n) (fun _ _ e => h.transport_homotopic e n) f

lemma move_id (x : H k (fibre π a.as) n) : h.move (𝟙 a) n x = x :=
  h.transport_refl x

lemma move_comp (f : a ⟶ b) (g : b ⟶ c) (x : H k (fibre π a.as) n) :
    h.move (f ≫ g) n x = h.move g n (h.move f n x) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient a.as b.as from f)
  obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient b.as c.as from g)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = f at hp
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q) = g at hq
  subst f g
  exact h.transport_trans p q x

lemma move_cup (f : a ⟶ b) {i j : ℕ} (x : H k (fibre π a.as) i)
    (y : H k (fibre π a.as) j) :
    h.move f (i+j) (cupH x y) = cupH (h.move f i x) (h.move f j y) := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective
    (show Path.Homotopic.Quotient a.as b.as from f)
  change FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) = f at hp
  subst f
  exact h.transport_cup p x y

section Rows
variable {E' : Type u} [TopologicalSpace E'] {π' : C(E',X)}
    (h : Condition k π')

def row (n : ℕ) : System k X where
  obj a := ModuleCat.of k (H k (fibre π' a.as) n)
  map f := ModuleCat.ofHom (h.move f n).toLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext h.move_id)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext (h.move_comp f g))

def pairing (i j : ℕ) : Pair (h.row i) (h.row j) (h.row (i+j)) where
  bil _ := cupH
  natural f x y := (h.move_cup f x y).symm

end Rows
end Monodromy.Singular.Fib.Condition
