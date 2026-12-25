module

public import ArbitraryMonodromy.DescendDeckTurn

@[expose] public section

/-! Deck transformations and periodic cochains. The action on labels
is on the right, and commutes with the change of label on every face. -/

noncomputable section
namespace Monodromy.Singular.Deck

variable {X : Type} [TopologicalSpace X] {b : X} {n : ℕ}
    {U V : Subgroup (G b)} {x y : W b n}

def shift (a : G b) (s : Simple b n) : Simple b n := (s.1,s.2*a)

def T (a : G b) (n : ℕ) : W b n →ₗ[ℚ] W b n :=
  LinearMap.funLeft ℚ ℚ (shift a)

lemma T_apply (a : G b) (x : W b n) (s : Simplex X n) (g : G b) :
    T a n x (s,g) = x (s,g*a) := rfl

lemma T_one (x : W b n) : T 1 n x = x := by
  funext s
  exact congrArg x (show (s.1,s.2 * 1) = s by rw [mul_one])

lemma T_mul (a g : G b) (x : W b n) : T a n (T g n x) = T (a*g) n x := by
  funext s
  exact congrArg x (Prod.ext rfl (mul_assoc _ _ _))

def Δ (a : G b) (n : ℕ) := T a n - LinearMap.id

lemma Δ_val (a : G b) (x : W b n) : Δ a n x = T a n x - x := rfl

def Invt (U : Subgroup (G b)) (x : W b n) := ∀ g ∈ U, T g n x = x

lemma Invt.lower (hx : Invt V x) (h : U ≤ V) : Invt U x :=
  fun a ha => hx a (h ha)

lemma Invt.sub (hx : Invt U x) (hy : Invt U y) : Invt U (x-y) :=
  fun g hg => by rw [map_sub,hx g hg,hy g hg]

lemma Invt.add (hx : Invt U x) (hy : Invt U y) : Invt U (x+y) :=
  fun g hg => by rw [map_add,hx g hg,hy g hg]

lemma invt_bot (x : W b n) : Invt ⊥ x := by
  intro g hg
  rw [Subgroup.mem_bot.mp hg,T_one]

lemma invt_copy (x : Scalar.co ℚ X n) : Invt U (copy b n x) := fun _ _ => rfl

lemma invt_zero (U : Subgroup (G b)) : Invt U (0 : W b n) := fun _ _ => map_zero _

lemma Invt.shift (hx : Invt U x) (hm : Mobile b) (a : G b) : Invt U (T a n x) :=
  fun g hg => by rw [T_mul,hm.comm g,← T_mul,hx g hg]

lemma Invt.delta (hx : Invt U x) (hm : Mobile b) (a : G b) : Invt U (Δ a n x) :=
  (hx.shift hm a).sub hx

lemma Invt.top (hx : Invt ⊤ x) (s : Simplex X n) (g : G b) : x (s,g) = x (s,1) := by
  simpa only [T_apply,one_mul] using congrFun (hx g (by trivial)) (s,1)

lemma copy_injective (b : X) (n : ℕ) : Function.Injective (copy b n) :=
  fun _ _ h => funext fun s => congrFun h (s,1)

variable [PathConnectedSpace X]

def translation (a : G b) : Semi.Map (semi b) (semi b) where
  app s := shift a s
  face _ _ := Prod.ext rfl (mul_assoc _ _ _).symm

lemma T_d (a : G b) (x : W b n) : T a (n+1) (d b n x) = d b n (T a n x) :=
  (theory b).pre_d (theory b) (translation a) x

lemma Δ_d (a : G b) (x : W b n) : Δ a (n+1) (d b n x) = d b n (Δ a n x) := by
  rw [Δ_val,T_d,Δ_val,map_sub]

lemma Invt.diff (hx : Invt U x) : Invt U (d b n x) :=
  fun g hg => by rw [T_d,hx g hg]

lemma dd (x : W b n) : d b (n+1) (d b n x) = 0 := (D b).dd n (Scalar.L ℚ Unit) x

def Bd (U : Subgroup (G b)) : ∀ {n : ℕ}, W b n → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, Invt U y ∧ d b n y = x

lemma Bd.lower (hx : Bd V x) (h : U ≤ V) : Bd U x := by
  cases n with
  | zero => exact hx
  | succ n =>
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨z,hz.lower h,rfl⟩

lemma Bd.add (hx : Bd U x) (hy : Bd U y) : Bd U (x+y) := by
  cases n with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    change x + y = 0
    rw [hx,hy,zero_add]
  | succ n =>
    obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨z+t,hz.add ht,map_add _ _ _⟩

lemma Bd.chain {z : W b n} (hx : Bd U (x-y)) (hy : Bd U (y-z)) : Bd U (x-z) := by
  rw [←sub_add_sub_cancel x y z]
  exact hx.add hy

lemma Bd.coboundary {x : W b n} (hx : Invt U x) : Bd U (d b n x) := ⟨x,hx,rfl⟩

lemma bd_zero (U : Subgroup (G b)) : Bd U (0 : W b n) := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨0,invt_zero _,map_zero _⟩

end Monodromy.Singular.Deck
