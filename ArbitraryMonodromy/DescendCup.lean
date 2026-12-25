module

public import ArbitraryMonodromy.DescendCycles

@[expose] public section

/-! Cup products on cycles descend along the two quotient maps. Both
section identities and compatibility with squares hold on the quotient. -/

noncomputable section
namespace Monodromy.LocalSystems.CochainData
open CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    (D : CochainData.{u,v,w} k X) {L M N : System k X}


def bilinearQuotient {U V W : Type w} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (I : Submodule k U) (J : Submodule k V) (f : U →ₗ[k] V →ₗ[k] W)
    (left : ∀ x ∈ I, ∀ y, f x y = 0) (right : ∀ y ∈ J, ∀ x, f x y = 0) :
    U ⧸ I →ₗ[k] V ⧸ J →ₗ[k] W := by
  let g := I.liftQ f (by
    intro x hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext (left x hx)))
  refine (J.liftQ g.flip ?_).flip
  intro y hy
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := I.mkQ_surjective z
  exact right y hy x

variable (c : Pair L M N) (a b t : ℕ) (e : a+b=t)

def cycleCup : D.cycles a L →ₗ[k] D.cycles b M →ₗ[k] D.cycles t N :=
  LinearMap.mk₂ k
    (fun x y => ⟨_,D.closed c a b t e x.val y.val x.property y.property⟩)
    (fun x y z => Subtype.ext (by simp))
    (fun r x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp))
    (fun r x y => Subtype.ext (by simp))

lemma cycleCup_val (x : D.cycles a L) (y : D.cycles b M) :
    (D.cycleCup c a b t e x y).val = D.cup c a b t e x.val y.val := rfl

lemma exact_left (x : D.cycles a L) (hx : x ∈ D.boundaries a L) (y : D.cycles b M) :
    D.toH t N (D.cycleCup c a b t e x y) = 0 := by
  cases a with
  | zero =>
    have h : x = 0 := hx
    rw [h,map_zero,LinearMap.zero_apply,map_zero]
  | succ a =>
    obtain ⟨p,rfl⟩ := LinearMap.mem_range.mp hx
    obtain rfl : t = (a+b)+1 := by omega
    apply (D.zero_iff _).mpr
    exact D.boundary_left c a b (a+b) rfl p y.val y.property

lemma exact_right (y : D.cycles b M) (hy : y ∈ D.boundaries b M) (x : D.cycles a L) :
    D.toH t N (D.cycleCup c a b t e x y) = 0 := by
  cases b with
  | zero =>
    have h : y = 0 := hy
    rw [h,map_zero,map_zero]
  | succ b =>
    obtain ⟨p,rfl⟩ := LinearMap.mem_range.mp hy
    subst t
    apply (D.zero_iff _).mpr
    exact D.boundary_right c a b (a+b) rfl x.val p x.property

def natCup : D.Group a L →ₗ[k] D.Group b M →ₗ[k] D.Group t N :=
  bilinearQuotient _ _ ((D.cycleCup c a b t e).compr₂ (D.toH t N))
    (D.exact_left c a b t e) (D.exact_right c a b t e)

lemma natCup_toH (x : D.cycles a L) (y : D.cycles b M) :
    D.natCup c a b t e (D.toH a L x) (D.toH b M y) =
      D.toH t N (D.cycleCup c a b t e x y) := rfl

lemma natCup_left (u : Global L) (z : D.Group a M) :
    D.natCup c 0 a a (zero_add a) (D.sectionClass u) z = D.change a (c.left u) z := by
  obtain ⟨x,rfl⟩ := D.onto a M z
  rw [sectionClass,natCup_toH,change_toH]
  apply congrArg (D.toH a N)
  exact Subtype.ext (D.left_unit c a u x.val)

lemma natCup_right (z : D.Group a L) (v : Global M) :
    D.natCup c a 0 a (add_zero a) z (D.sectionClass v) = D.change a (c.right v) z := by
  obtain ⟨x,rfl⟩ := D.onto a L z
  rw [sectionClass,natCup_toH,change_toH]
  apply congrArg (D.toH a N)
  exact Subtype.ext (D.right_unit c a x.val v)

variable {c} {L' M' N' : System k X} {d : Pair L' M' N'}
    {f : L ⟶ L'} {g : M ⟶ M'} {h : N ⟶ N'}

lemma natCup_natural (sq : Square c d f g h) (x : D.Group a L) (y : D.Group b M) :
    D.change t h (D.natCup c a b t e x y) =
      D.natCup d a b t e (D.change a f x) (D.change b g y) := by
  obtain ⟨u,rfl⟩ := D.onto a L x
  obtain ⟨v,rfl⟩ := D.onto b M y
  rw [D.natCup_toH,D.change_toH,D.change_toH,D.change_toH,D.natCup_toH]
  apply congrArg (D.toH t N')
  exact Subtype.ext (D.cup_natural sq a b t e u.val v.val)

end Monodromy.LocalSystems.CochainData
