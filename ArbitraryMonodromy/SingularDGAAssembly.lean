module

public import ArbitraryMonodromy.SingularDGABoundary
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! Assemble the simplex algebras by taking a cone on the compatible
proper-face assignments. A new simplex carries exactly one outgoing
restriction for each face. Every compatible boundary admits a lift. -/

noncomputable section
namespace Monodromy.PL.DGA
variable {k : Type} [Field k] {p q r n i j : ℕ}

namespace Lower
variable (L : Lower k p)

def build (cone : ∀ B : DGA k, B.Cone) : Layer k p where
  A := (cone (algebra L)).A
  contract := (cone (algebra L)).contract
  target q h := (L q h).A
  res q h f := (eval L q h f).comp (cone (algebra L)).res

def Assembled (P : Layer k p) : Prop :=
  ∀ (eq : ∀ q h, P.target q h = (L q h).A) (n : ℕ),
    (∀ x : P.A.obj n, Compatible L
      (fun s => ((P.res s.q s.h s.f).cast (eq _ _)).map n x)) ∧
    (∀ b : Assignment L n, Compatible L b → ∃ x : P.A.obj n,
      ∀ q h f, ((P.res q h f).cast (eq _ _)).map n x = b ⟨q,h,f⟩)

lemma assembled (cone : ∀ B : DGA k, B.Cone) : Assembled L (build L cone) := by
  intro eq n
  constructor
  · intro x
    exact ((cone (algebra L)).res.map n x).property
  · intro b hb
    let a : (algebra L).obj n := ⟨b,hb⟩
    obtain ⟨x,hx⟩ := (cone (algebra L)).onto n a
    exact ⟨x,fun q h f => congrArg ((eval L q h f).map n) hx⟩

end Lower

variable (cone : ∀ B : DGA k, B.Cone)

def layers (p : ℕ) : Layer k p :=
  Nat.strongRecOn (motive := Layer k) p (fun _ L => Lower.build L cone)

def lower (p : ℕ) : Lower k p := fun q _ => layers cone q

lemma recurrence (p : ℕ) : layers cone p = Lower.build (lower cone p) cone :=
  Nat.strongRecOn_eq (motive := Layer k) (fun _ L => Lower.build L cone) p

abbrev stage (p : ℕ) := (layers cone p).A

lemma target {p q : ℕ} (h : q < p) : (layers cone p).target q h = stage cone q := by
  rw [recurrence]
  rfl

def proper (h : q < p) (f : Face q p) : (stage cone p).Hom (stage cone q) :=
  ((layers cone p).res q h f).cast (target cone h)

lemma assembled (p : ℕ) : Lower.Assembled (lower cone p) (layers cone p) := by
  rw [recurrence]
  exact Lower.assembled _ _

lemma proper_comp (hq : q < p) (hr : r < q) (f : Face q p) (g : Face r q)
    (n : ℕ) (x : (stage cone p).obj n) :
    (proper cone hr g).map n ((proper cone hq f).map n x) =
      (proper cone (lt_trans hr hq) (g.trans f)).map n x :=
  (assembled cone p (fun _ h => target cone h) n).1 x q hq f r hr g (target cone hr)

lemma proper_extend (p n : ℕ) (b : ∀ q, q < p → Face q p → (stage cone q).obj n)
    (hb : ∀ q hq f r (hr : r < q) (g : Face r q),
      (proper cone hr g).map n (b q hq f) = b r (lt_trans hr hq) (g.trans f)) :
    ∃ x : (stage cone p).obj n, ∀ q h f, (proper cone h f).map n x = b q h f :=
  (assembled cone p (fun _ h => target cone h) n).2
    (fun s => b s.q s.h s.f) (fun q hq f r hr g _ => hb q hq f r hr g)

end Monodromy.PL.DGA
