module

public import ArbitraryMonodromy.RowProducts

@[expose] public section

/-! The E₂ identification now refers only to the local systems on the
given topological space. Derive the pointwise version and its naturality. -/

noncomputable section
namespace Monodromy.LocalSystems
open CategoryTheory CategoryTheory.Category
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X] (b : X)

open TensorProduct Pages
variable {L M N : System k X}

variable {A : FundamentalGroupoid X → Type u} [∀ x, CommRing (A x)] [∀ x, Algebra k (A x)]
    (F : Fibre k A) {x y z : FundamentalGroupoid X}

lemma Fibre.graded [PathConnectedSpace X] (H : WeightedCI (F.grade ⟨b⟩)) : F.Graded := by
  obtain ⟨ι,_,wt,I,_,_,_,⟨e⟩⟩ := H.minimize
  have mul (i j) (a c : A ⟨b⟩) (ha : a ∈ F.grade ⟨b⟩ i) (hc : c ∈ F.grade ⟨b⟩ j) :
      a*c ∈ F.grade ⟨b⟩ (i+j) := by
    obtain ⟨p,hp,ep⟩ := mem_piece.mp ((e.mem _ _).mpr ha)
    obtain ⟨q,hq,eq⟩ := mem_piece.mp ((e.mem _ _).mpr hc)
    rw [← e.mem,map_mul]
    exact mem_piece.mpr ⟨p*q,hp.mul hq,by rw [map_mul,ep,eq]⟩
  intro x i j a c ha hc
  have he := F.stable (path b x).hom _ _ (mul i j _ _
    (F.stable (path b x).inv i a ha) (F.stable (path b x).inv j c hc))
  have inv (u : A x) : F.map (path b x).hom (F.map (path b x).inv u) = u := by
    rw [← AlgHom.comp_apply,← F.comp,Iso.inv_hom_id,F.id]; rfl
  rwa [map_mul,inv,inv] at he

/-- A natural identification E₂ᵃⁱ(M) ≅ Hᵃ(B, M ⊗ Aⁱ). -/
structure Formula (F : Fibre k A) (E : Sequence.{u,v,w} k X) (C : Cohomology.{u,v,w} k X) where
  iso : ∀ M a i, term E.obj 0 M a i ≅ (C.H a).obj (F.row M i)
  natural : ∀ {M N} (f : M ⟶ N) a i,
    atPage (E := E.obj) (E.map f) 0 a i ≫ (iso N a i).hom =
      (iso M a i).hom ≫ (C.H a).map (F.rowMap f i)

variable [PathConnectedSpace X] {C : Cohomology.{u,v,w} k X} {E : Sequence.{u,v,w} k X}
    {F} (I : Formula F E C)

def Formula.based :
    Serre.Identification (F.action b) (restricted b E) (C.base b) where
  iso M a i := I.iso (system b M) a i ≪≫ (C.H a).mapIso (F.rowIso b M i)
  coeff f := E.map (change b f)
  natural := by
    intro M N f a i
    change atPage (E := E.obj) (E.map (change b f)) 0 a i ≫
        ((I.iso (system b N) a i).hom ≫ (C.H a).map (F.rowIso b N i).hom) =
      ((I.iso (system b M) a i).hom ≫ (C.H a).map (F.rowIso b M i).hom) ≫
        (C.H a).map (change b (Serre.rowChange (F.action b) f i))
    rw [← assoc,
      I.natural,assoc,assoc,← Functor.map_comp,← Functor.map_comp,F.rowIso_natural b f i]

lemma Formula.based_embed (M : Rep.{u} k (FundamentalGroup X b)) (a i : ℤ) :
    (I.based b).embed M a i = (I.iso (system b M) a i).hom ≫ (C.H a).map (F.toTotal b M i) := by
  rw [Fibre.toTotal,Functor.map_comp,← assoc]
  rfl

end Monodromy.LocalSystems
