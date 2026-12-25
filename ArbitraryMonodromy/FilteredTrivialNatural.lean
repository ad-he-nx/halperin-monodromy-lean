module

public import ArbitraryMonodromy.FilteredTrivial
public import ArbitraryMonodromy.DescendUCTNatural

@[expose] public section

/-! Compatibility of the canonical trivialization with linear maps
of local systems and pairings. -/

noncomputable section
namespace Monodromy.Singular.Vertical
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] (π : ContinuousMap Y X)
    {L : System k X} {M : System k Y} {n : ℕ}

open Filtered
variable {r : ℤ}


variable {L' L'' : System k X}

lemma trivial_natural (f : L ⟶ L') (x : X) :
    (trivial π L x).hom ≫ UCT.coeff (fiber π x) (f.app ⟨x⟩).hom =
      (pullback (inc π x)).map ((pullback π).map f) ≫ (trivial π L' x).hom := by
  apply NatTrans.ext
  funext y
  rw [NatTrans.comp_app,NatTrans.comp_app,trivial_app,trivial_app]
  exact f.naturality _

lemma trivialH_natural (f : L ⟶ L') (n : ℕ) (x : X)
    (z : (D k (fiber π x)).Group n (coeff π L x)) :
    UCT.hom (fiber π x) n (f.app ⟨x⟩).hom (trivialH π L n x z) =
      trivialH π L' n x ((D k _).change n ((pullback (inc π x)).map ((pullback π).map f)) z) := by
  have e := congrArg ((D k (fiber π x)).change n) (trivial_natural π f x)
  rw [CochainData.change_comp,CochainData.change_comp] at e
  exact LinearMap.congr_fun e z

lemma trivial_pair (c : Pair L L' L'') (x : X) :
    Square ((c.pullback π).pullback (inc π x)) (UCT.pair (fiber π x) (c.bil ⟨x⟩))
      (trivial π L x).hom (trivial π L' x).hom (trivial π L'' x).hom := by
  intro y a b
  rw [trivial_app,trivial_app,trivial_app]
  exact (c.natural _ a b).symm

theorem trivialH_cup (c : Pair L L' L'') (x : X) {i j : ℕ}
    (a : (D k (fiber π x)).Group i (coeff π L x))
    (b : (D k (fiber π x)).Group j (coeff π L' x)) :
    UCT.cup (c.bil ⟨x⟩) (trivialH π L i x a) (trivialH π L' j x b) =
      trivialH π L'' (i+j) x ((D k _).natCup
        ((c.pullback π).pullback (inc π x)) i j (i+j) rfl a b) :=
  ((D k _).natCup_natural i j (i+j) rfl (trivial_pair π c x) a b).symm

end Monodromy.Singular.Vertical
