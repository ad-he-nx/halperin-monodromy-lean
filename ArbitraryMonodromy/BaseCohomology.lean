module

public import ArbitraryMonodromy.RowCoefficients

@[expose] public section

/-! Ordinary coefficient cohomology and its cup product. Target integer
degrees are explicit arguments to avoid casts such as (0+a) versus a. -/

noncomputable section
namespace Monodromy.Serre
open CategoryTheory Module TensorProduct Pages Coefficients
universe u v w
variable {k A : Type u} [Field k] {G : Type v} [Group G] [CommRing A] [Algebra k A]
    {P : GradedAction k G A} {p : Projectors P}
    {E : Family.{u,_,w} k (Rep.{u} k G)} {n : ℕ}
    {M N R : Rep.{u} k G}

def left (b : Pair M N R) (u : Fixed M) : N ⟶ R :=
  arrow (b.bil u.val) (by
    intro g x
    have e := b.comm g u.val x
    rw [u.property] at e
    exact e)

def right (b : Pair M N R) (v : Fixed N) : M ⟶ R :=
  arrow (b.bil.flip v.val) (by
    intro g x
    have e := b.comm g x v.val
    rw [v.property] at e
    exact e)

def withFibre (P : GradedAction k G A) (b : Pair M N R) :
    Pair (total P M) (total P N) (total P R) where
  bil := b.times
  comm := b.equivariant P

/-- Only the degree-zero evaluation laws of the base cup product are used.
An element fixed by the group gives a cohomology class naturally. -/
structure Base (k : Type u) (G : Type v) [Field k] [Group G] where
  H : Cohomology.{u,v,w} k G
  additive : ∀ a, (H a).Additive
  cl : ∀ {M : Rep.{u} k G}, Fixed M → (H 0).obj M
  natural : ∀ {M N} (f : M ⟶ N) x, cl (Fixed.map f x) = ((H 0).map f).hom (cl x)
  cup : ∀ {M N R} (_ : Pair M N R) (a b t : ℤ), a+b = t →
    (H a).obj M →ₗ[k] (H b).obj N →ₗ[k] (H t).obj R
  left_unit : ∀ {M N R} (b : Pair M N R) a (u : Fixed M) x,
    cup b 0 a a (zero_add a) (cl u) x = ((H a).map (left b u)).hom x
  right_unit : ∀ {M N R} (b : Pair M N R) a x (v : Fixed N),
    cup b a 0 a (add_zero a) x (cl v) = ((H a).map (right b v)).hom x

/-- The standard E₂ page formula in each bidegree, natural for maps of
coefficients. The functor H is the cohomology of the base with coefficients. -/
structure Identification (P : GradedAction k G A) (E : Family.{u,_,w} k (Rep.{u} k G))
    (C : Base.{u,v,w} k G) where
  iso : ∀ M a i, term E 0 M a i ≅ (C.H a).obj (row P M i)
  coeff : ∀ {M N}, (M ⟶ N) → (E M ⟶ E N)
  natural : ∀ {M N} (f : M ⟶ N) a i,
    atPage (E := E) (coeff f) 0 a i ≫ (iso N a i).hom =
      (iso M a i).hom ≫ (C.H a).map (rowChange P f i)

variable {C : Base.{u,v,w} k G} (I : Identification P E C)

def Identification.embed (M : Rep.{u} k G) (a i : ℤ) :
    term E 0 M a i ⟶ Col P C.H a M :=
  (I.iso M a i).hom ≫ (C.H a).map (includeRow P M i)

def Identification.project (p : Projectors P) (M : Rep.{u} k G) (a i : ℤ) :
    Col P C.H a M ⟶ term E 0 M a i :=
  (C.H a).map (projectRow p M i) ≫ (I.iso M a i).inv

open CategoryTheory.Category in
abbrev Identification.second (p : Projectors P) : SecondPage p E where
  H := C.H
  additive := C.additive
  cl := C.cl
  cl_map := C.natural
  enter M a i := (I.embed M a i).hom
  read M a i := (I.project p M a i).hom
  read_enter := by
    intro M a i x
    have he : I.embed M a i ≫ I.project p M a i = 𝟙 _ := by
      rw [embed,project,assoc,← assoc ((C.H a).map _),← Functor.map_comp,
        include_project,(C.H a).map_id,id_comp,Iso.hom_inv_id]
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,he]
    rfl
  enter_read := by
    intro M a i x
    have he : I.project p M a i ≫ I.embed M a i = (C.H a).map (out p M i) := by
      rw [embed,project,assoc,Iso.inv_hom_id_assoc,← Functor.map_comp,project_include]
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,he]
  coeff := I.coeff
  coeff_enter := by
    intro M N f a i x
    have he : atPage (E := E) (I.coeff f) 0 a i ≫ I.embed N a i =
        I.embed M a i ≫ (C.H a).map (change P f) := by
      rw [embed,embed,← assoc,I.natural,assoc,assoc,← Functor.map_comp,← Functor.map_comp,
        include_change]
    rw [← LinearMap.comp_apply,← ModuleCat.hom_comp,he,ModuleCat.hom_comp,LinearMap.comp_apply]

end Monodromy.Serre
