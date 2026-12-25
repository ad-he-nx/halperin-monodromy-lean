module

public import ArbitraryMonodromy.BarConnected
public import ArbitraryMonodromy.BarSquare
public import ArbitraryMonodromy.ProjectionCore
public import ArbitraryMonodromy.FilteredAssemble

/-! Contravariant complexes on all the simplices of a simplicial set. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Shape LocalSystems.SimplexData
variable {S : Shape} {p q r m n i j : ℕ}

abbrev Ord (q p : ℕ) := Fin (q+1) →o Fin (p+1)

structure System (S : Shape) where
  obj {p : ℕ} (a : S.obj p) : Cx
  res {p q : ℕ} {a : S.obj p} {b : S.obj q} (f : Ord q p)
    (e : S.face a f = b) : (obj a).Map (obj b)
  self {p : ℕ} (a : S.obj p) (n : ℕ) (x : (obj a).obj n) :
    (res OrderHom.id (S.face_id a)).app n x = x
  comp {p q r : ℕ} {a : S.obj p} {b : S.obj q} {c : S.obj r}
    (f : Ord q p) (g : Ord r q) (e : S.face a f = b) (h : S.face b g = c)
    (k : S.face a (f.comp g) = c) (n : ℕ) (x : (obj a).obj n) :
      (res g h).app n ((res f e).app n x) = (res (f.comp g) k).app n x

lemma compose {a : S.obj p} {b : S.obj q} {c : S.obj r} {f : Ord q p} {g : Ord r q}
    (e : S.face a f = b) (h : S.face b g = c) : S.face a (f.comp g) = c := by
  rw [← S.face_comp,e,h]

namespace System
variable (D : System S) {a : S.obj p} {b : S.obj q} {c : S.obj r}
    {f : Ord q p} {g : Ord r q}

abbrev V (a : S.obj p) (n : ℕ) := (D.obj a).obj n

abbrev pull (e : S.face a f = b) (x : D.V a n) : D.V b n := (D.res f e).app n x

lemma same {w : Ord q p} (e : S.face a f = b) (h : S.face a w = b) (eq : f=w)
    (x : D.V a n) : D.pull e x = D.pull h x := by subst w; rfl

lemma twice (e : S.face a f = b) (h : S.face b g = c)
    {w : Ord r p} (l : S.face a w = c) (eq : f.comp g = w) (x : D.V a n) :
    D.pull h (D.pull e x) = D.pull l x := by
  subst w
  exact D.comp f g e h l _ _

abbrev Layer (n p : ℕ) := ∀ a : S.obj p, D.V a n
abbrev Values (n : ℕ) := ∀ p : ℕ, D.Layer n p

def Compat (u : D.Layer n p) (v : D.Layer n q) : Prop :=
  ∀ (a : S.obj p) (b : S.obj q) (f : Ord q p) (e : S.face a f = b), D.pull e (u a) = v b

def Coherent (x : D.Values n) := ∀ p q, D.Compat (x p) (x q)

abbrev Lower (n p : ℕ) := ∀ q, q < p → D.Layer n q

def Full (u : D.Lower n p) :=
  ∀ q h r k, D.Compat (u q h) (u r k)

abbrev Boundary (a : S.obj p) (n : ℕ) :=
  ∀ (q : ℕ), q < p → ∀ f : Ord q p, D.V (S.face a f) n

def Matches (v : D.Boundary a n) : Prop :=
  ∀ q h (f : Ord q p) r k (g : Ord r p) (d : Ord r q) (e : f.comp d = g),
    D.pull ((S.face_comp a f d).trans (congrArg (S.face a) e)) (v q h f) = v r k g

def Restricts (x : D.V a n) (v : D.Boundary a n) : Prop :=
  ∀ q h (f : Ord q p), D.pull (show S.face a f = S.face a f from rfl) x = v q h f

def Extend : Prop :=
  ∀ {p : ℕ} (a : S.obj p) (n : ℕ) (v : D.Boundary a n), D.Matches v →
    ∃ x, D.Restricts x v

def atFaces (u : D.Lower n p) (a : S.obj p) : D.Boundary a n :=
  fun q h f => u q h (S.face a f)

lemma match_faces {u : D.Lower n p} (hu : D.Full u) (a : S.obj p) :
    D.Matches (D.atFaces u a) := fun _ h _ _ k _ d _ => hu _ h _ k _ _ d _

end System

def MinDim (s : S.obj p) (q : ℕ) :=
  ∀ r, r < q → ∀ (a : S.obj r) (f : Ord p r), S.face a f ≠ s

lemma minimize (s : S.obj p) :
    ∃ q, q ≤ p ∧ MinDim s q ∧ ∃ (a : S.obj q) (f : Ord p q), S.face a f = s := by
  classical
  have he : ∃ q, ∃ (a : S.obj q) (f : Ord p q), S.face a f = s :=
    ⟨p,s,OrderHom.id,S.face_id s⟩
  exact ⟨Nat.find he,Nat.find_min' he ⟨s,OrderHom.id,S.face_id s⟩,
    fun r h a f e => Nat.find_min he h ⟨a,f,e⟩,Nat.find_spec he⟩

namespace MinDim
variable {s : S.obj p} {a b : S.obj q} {f g : Ord p q}

lemma surj (h : MinDim s q) (e : S.face a f = s) : Function.Surjective f := by
  intro i
  cases q with
  | zero => exact ⟨0,by omega⟩
  | succ q =>
    by_contra! hn
    obtain ⟨u,hu⟩ := Singular.missVertex f i hn
    exact h q (by omega) _ u ((S.face_comp a (omitAt q i) u).trans (by rw [hu,e]))

lemma target (h : MinDim s q) (e : S.face a f = s) : MinDim a q :=
  fun r hr t _ he => h r hr t _ (compose he e)

lemma unique (h : MinDim s q) (e : S.face a f = s) (e' : S.face b g = s) :
    f=g := by
  apply OrderHom.ext
  funext i
  obtain ⟨u,hu,hi⟩ := Singular.ordinalSection (h.surj e) i
  have ea : S.face b (g.comp u) = a := by
    rw [← S.face_comp,e',← e,S.face_comp,hu,S.face_id]
  have eq : g (u (f i)) = f i :=
    DFunLike.congr_fun (Singular.ordinalRigid _ ((h.target e).surj ea)) (f i)
  rwa [hi,eq_comm] at eq
end MinDim
end Monodromy.PL.Bar
