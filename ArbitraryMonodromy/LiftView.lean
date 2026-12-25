module

public import ArbitraryMonodromy.LiftData
public import ArbitraryMonodromy.SerreSequence

@[expose] public section

/-! Trivialize a pulled-back local system over a simplex by transport to its first vertex. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}

variable {p : ℕ} {π : C(Y,X)} {s : Simplex X p}
namespace Lift
variable {L M N : System k X}
open SimplexData

abbrev stalk (s : Simplex X p) := FundamentalGroupoid.mk (s (first p))

def link (a : Lift π s n) : FundamentalGroupoid.mk (π (a.σ (first n))) ⟶ stalk s :=
  eqToHom (congrArg (fun σ : Simplex X n => FundamentalGroupoid.mk (σ (first n))) a.eqn) ≫
    edge s (onDelta a.θ (first n)) (first p)

lemma edge_eqn (α β : Simplex X n) (e : α = β) (u v : Delta n) :
    edge α u v ≫ eqToHom (congrArg (fun σ => FundamentalGroupoid.mk (σ v)) e) =
      eqToHom (congrArg (fun σ => FundamentalGroupoid.mk (σ u)) e) ≫ edge β u v := by
  subst α
  simp

lemma link_face (a : Lift π s n) (f : Fin (m+1) →o Fin (n+1)) :
    (FundamentalGroupoid.map π).map (edge a.σ (onDelta f (first m)) (first n)) ≫ a.link =
      (a.face f).link := by
  erw [← edge_post,link,← Category.assoc,edge_eqn _ _ a.eqn,edge_comp,Category.assoc,edge_trans]
  unfold link
  have he : onDelta (a.face f).θ (first m) = onDelta a.θ (onDelta f (first m)) := by
    change onDelta (a.θ.comp f) _ = _
    rw [onDelta_comp]
    rfl
  have aux {x : FundamentalGroupoid X} {v u : Delta p} (h : u = v)
      (e : x = FundamentalGroupoid.mk (s u)) (e' : x = FundamentalGroupoid.mk (s v)) :
      eqToHom e ≫ edge s u (first p) = eqToHom e' ≫ edge s v (first p) := by
    subst v
    rfl
  exact aux he.symm _ _

lemma link_sub (f : Fin (m+1) →o Fin (p+1)) (a : Lift π (s.comp (onDelta f)) n) :
    a.link ≫ edge s (onDelta f (first m)) (first p) = (sub f a).link := by
  rw [link,edge_comp,Category.assoc,edge_trans]
  have aux {x : FundamentalGroupoid X} {v u : Delta p} (h : u = v)
      (e : x = FundamentalGroupoid.mk (s u)) (e' : x = FundamentalGroupoid.mk (s v)) :
      eqToHom e ≫ edge s u (first p) = eqToHom e' ≫ edge s v (first p) := by
    subst v
    rfl
  apply aux
  change _ = onDelta (f.comp a.θ) _
  rw [onDelta_comp]
  rfl

def atLift (L : System k X) (a : Lift π s n) :
    L.obj ⟨π (a.σ (first n))⟩ ≃ₗ[k] L.obj (stalk s) :=
  (L.mapIso (asIso a.link)).toLinearEquiv

def view (π : C(Y,X)) (s : Simplex X p) (L : System k X) (n : ℕ) :
    Cochains ((pullback π).obj L) n →ₗ[k] (Lift π s n → L.obj (stalk s)) where
  toFun x a := atLift L a (x a.σ)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

lemma view_face (x : Cochains ((pullback π).obj L) m) (a : Lift π s n)
    (f : Fin (m+1) →o Fin (n+1)) :
    view π s L n (pull ((pullback π).obj L) f x) a = view π s L m x (a.face f) := by
  change (L.map a.link).hom ((L.map ((FundamentalGroupoid.map π).map
    (edge a.σ (onDelta f (first m)) (first n)))).hom (x (a.face f).σ)) =
    (L.map (a.face f).link).hom _
  erw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,link_face]
  rfl

lemma view_sub (x : Cochains ((pullback π).obj L) n)
    (f : Fin (m+1) →o Fin (p+1)) (a : Lift π (s.comp (onDelta f)) n) :
    (L.map (edge s (onDelta f (first m)) (first p))).hom
      (view π (s.comp (onDelta f)) L n x a) = view π s L n x (sub f a) := by
  change (L.map _).hom ((L.map a.link).hom (x a.σ)) = (L.map (sub f a).link).hom (x a.σ)
  erw [← LinearMap.comp_apply,← ModuleCat.hom_comp,← L.map_comp,link_sub]
  rfl

lemma view_d (x : Cochains ((pullback π).obj L) n) :
    view π s L (n+1) ((totalCochains k π).d n L x) =
      d π s (L.obj (stalk s)) n (view π s L n x) := by
  let M := (pullback π).obj L
  change view π s L (n+1) ((Singular.D k Y).d n M x) = _
  erw [d_sum,map_sum]
  funext a
  rw [Finset.sum_apply,d_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,Pi.smul_apply,view_face]

lemma view_change (f : L ⟶ M) (x : Cochains ((pullback π).obj L) n) (a : Lift π s n) :
    view π s M n (change ((pullback π).map f) n x) a =
      (f.app (stalk s)).hom (view π s L n x a) := by
  have H := congrArg ModuleCat.Hom.hom (f.naturality a.link)
  rw [ModuleCat.hom_comp,ModuleCat.hom_comp] at H
  exact DFunLike.congr_fun H.symm (x a.σ)

lemma view_cup (c : Pair L M N) (e : a+b=t)
    (x : Cochains ((pullback π).obj L) a) (y : Cochains ((pullback π).obj M) b)
    (z : Lift π s t) :
    view π s N t ((totalCochains k π).cup c a b t e x y) z =
      c.bil (stalk s) (view π s L a x (z.face (front e))) (view π s M b y (z.face (back e))) := by
  rw [← view_face,← view_face]
  exact (c.natural z.link _ _).symm

end Lift

end Monodromy.Singular
