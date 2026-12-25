module

public import ArbitraryMonodromy.DescendScalarRead
public import ArbitraryMonodromy.LiftProduct
public import ArbitraryMonodromy.FirstCollapse

@[expose] public section

/-! The multiplicative Serre sequence over a simply connected base.
The row coefficients are the actual graded pieces of fibre cohomology.
No finite-dimensionality or algebra presentation is required. -/

noncomputable section
namespace Monodromy.Singular.Fib.SerreLifting
open LocalSystems LocalSystems.SimplexData CategoryTheory Filtered
universe u
variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] {π : C(Y,X)} (h : SerreLifting π) (b : X) {p q r t j : ℕ}

abbrev values (π : C(Y,X)) (b : X) (k : Type u) [Field k] (q : ℕ) :=
  constant X (ModuleCat.of k (H k (fibre π b) q))

def scalarRow (k : Type u) [Field k] (q : ℕ) :
    FirstRow π (Scalar.L k X) (values π b k q) q where
  read p := h.read b k p q
  injective p := h.read_inj b k p q
  image p x := (h.read_normal b (k:=k) (p:=p) (q:=q) x).trans
    (normalized_iff (L:=values π b k q) (p:=p) x).symm
  chain p x := by
    funext s
    exact (ordinaryD_apply (V := ModuleCat.of k (H k (fibre π b) q))
      (h.read b k p q x) s).trans (h.read_d b x s).symm

def scalarSecond (k : Type u) [Field k] (p q : ℕ) :
    (T k π).E 2 (p,q) ≃ₗ[k] Ordinary (ModuleCat.of k (H k (fibre π b) q)) X p :=
  LinearEquiv.ofBijective ((h.scalarRow b k q).descend p)
    ((h.scalarRow b k q).bijective (normalization k X) p)

lemma toBase_cup (s : Simplex X p) (x : Lift.H π s (ModuleCat.of k k) q)
    (y : Lift.H π s (ModuleCat.of k k) j) :
    h.toBase b k s (q+j) (Lift.cup π s (LinearMap.mul k k) x y) =
      cupH (h.toBase b k s q x) (h.toBase b k s j y) := by
  obtain ⟨a,rfl⟩ := (h.lift _ s q).surjective x
  obtain ⟨d,rfl⟩ := (h.lift _ s j).surjective y
  rw [Lift.restrict_cup,toBase_restrict,toBase_restrict,toBase_restrict]
  change (h.condition k).move _ _ (mapH k _ _ (cupH a d)) = _
  rw [mapH_cup,(h.condition k).move_cup]

abbrev mult (π : C(Y,X)) (k : Type u) [Field k] := pairing π k (scalarPair k X)

lemma sumGrade (p q r j : ℕ) : ((p,q) : Index) + ((r,j) : Index) =
    ((↑(p+r),↑(q+j)) : Index) := FirstFormula.sumNat rfl (Int.natCast_add q j).symm

set_option maxHeartbeats 600000 in
omit [SimplyConnectedSpace X] in
private lemma extract_product (s : Simplex X (p+r))
    (x : (T k π).Z 1 (p,q)) (y : (T k π).Z 1 (r,j))
    (u : Lift.AbsCycles π s (Scalar.L k X) q) (v : Lift.AbsCycles π s (Scalar.L k X) j)
    (hx : Lift.RelExact (Lift.subC π s (front (show p+r=p+r from rfl))
      (ModuleCat.of k k) (p+q) (Lift.observe π s (Scalar.L k X) (p+q) x.val) -
      Lift.baseCup π _ (ModuleCat.of k k) rfl
        (Lift.subC π s (front (show p+r=p+r from rfl)) (ModuleCat.of k k) q u.val)))
    (hy : Lift.RelExact (Lift.subC π s (back (show p+r=p+r from rfl))
      (ModuleCat.of k k) (r+j) (Lift.observe π s (Scalar.L k X) (r+j) y.val) -
      Lift.baseCup π _ (ModuleCat.of k k) rfl
        (Lift.subC π s (back (show p+r=p+r from rfl)) (ModuleCat.of k k) j v.val))) :
    (h.shift k).extract (Scalar.L k X) s (q+j) ((T k π).cl 1 _
      (Lift.Calculation.prodZ (scalarPair k X) rfl x y)) =
      (-1:k)^(q*r) • Lift.cup π s (LinearMap.mul k k) ((Lift.D k π s).toH q _ u)
        ((Lift.D k π s).toH j _ v) := by
  let z : Lift.AbsCycles π s (Scalar.L k X) (q+j) :=
    (Lift.D k π s).cycleCup (UCT.pair Unit (LinearMap.mul k k)) q j (q+j) rfl u v
  change _ = (-1:k)^(q*r) • (Lift.D k π s).toH (q+j) _ z
  rw [← map_smul,(h.shift k).extract_spec,Lift.Calculation.observed_prod,map_smul]
  exact Lift.signed_cup (V:=ModuleCat.of k k) (W:=ModuleCat.of k k) (U:=ModuleCat.of k k)
    (fun s i _ n => h.sub_bijective s (omitAt _ i) (ModuleCat.of k k) n)
    (LinearMap.mul k k) rfl (u := u.val) (v := v.val) u.property v.property hx hy

lemma read_product (x : (T k π).E 1 (p,q)) (y : (T k π).E 1 (r,j)) :
    (h.scalarRow b k (q+j)).read (p+r) ((mult π k).onE 1 (sumGrade p q r j) x y) =
      (-1:k)^(q*r) • (base k X).cup (UCT.pair X cupH) p r (p+r) rfl
        ((h.scalarRow b k q).read p x) ((h.scalarRow b k j).read r y) := by
  have hn {a d : ℕ} (x : (T k π).E 1 (a,d)) :
      Normalized ((h.scalarRow b k d).read a x) :=
    ((h.scalarRow b k d).image _ _).mp ⟨_,rfl⟩
  refine normalized_ext (hn _) (Lift.normalized_product _ rfl _ (hn x) (hn y)) ?_
  intro a
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨w,rfl⟩ := Filtered.repr y
  let f := front (show p+r=p+r from rfl)
  let g := back (show p+r=p+r from rfl)
  obtain ⟨u,hu,Eu⟩ := h.extendFace b a.val f z
  obtain ⟨v,hv,Ev⟩ := h.extendFace b a.val g w
  change h.read b k (p+r) (q+j) ((T k π).cl 1 _
    (Lift.Calculation.prodZ (scalarPair k X) rfl z w)) a.val =
    (-1:k)^(q*r) • cupH (h.read b k p q ((T k π).cl 1 _ z) (a.val.comp (onDelta f)))
      (h.read b k r j ((T k π).cl 1 _ w) (a.val.comp (onDelta g)))
  rw [read_apply,h.extract_product a.val z w u v hu hv,map_smul,Eu,Ev,toBase_cup]
  rfl

set_option maxHeartbeats 600000 in
theorem scalarSecond_cup (x : (T k π).E 2 (p,q)) (y : (T k π).E 2 (r,j)) :
    h.scalarSecond b k (p+r) (q+j) ((mult π k).onE 2 (sumGrade p q r j) x y) =
      (-1:k)^(q*r) • UCT.cup (X:=X) (a:=p) (b:=r)
        (cupH (k:=k) (X:=fibre π b) (a:=q) (b:=j)) (h.scalarSecond b k p q x) (h.scalarSecond b k r j y) := by
  obtain ⟨z,rfl⟩ := Filtered.repr x
  obtain ⟨w,rfl⟩ := Filtered.repr y
  change (h.scalarRow b k (q+j)).descend _ _ = (-1:k)^(q*r) •
    (base k X).natCup (UCT.pair X cupH) p r (p+r) rfl
      ((h.scalarRow b k q).descend _ _) ((h.scalarRow b k j).descend _ _)
  erw [Filtered.Pair.onE_cl,FirstRow.descend_cl,FirstRow.descend_cl,FirstRow.descend_cl,
    CochainData.natCup_toH,← map_smul]
  apply congrArg ((base k X).toH (p+r) _)
  apply Subtype.ext
  erw [FirstRow.cycle_val,Submodule.coe_smul_of_tower,CochainData.cycleCup_val,
    FirstRow.cycle_val,FirstRow.cycle_val]
  exact h.read_product b ((T k π).forgetZ 1 (p,q) z) ((T k π).forgetZ 1 (r,j) w)

end Monodromy.Singular.Fib.SerreLifting
