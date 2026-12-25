module

public import ArbitraryMonodromy.FilteredDeckRead

@[expose] public section

/-! Splitting off a union of simplicial components. Extension by zero
commutes with cochains, including in the case of infinitely many
components. -/

noncomputable section
namespace Monodromy.PL.Shape
open LocalSystems LocalSystems.SimplexData
variable {A B A' B' : Shape} {p q n : ℕ}

namespace Hom

structure Component (u : A.Hom B) : Prop where
  inj : ∀ n, Function.Injective (u.app n)
  closed : ∀ {p q} (b : B.obj p) (f : Fin (q+1) →o Fin (p+1)),
    B.face b f ∈ Set.range (u.app q) → b ∈ Set.range (u.app p)

namespace Component
variable {u : A.Hom B} (h : u.Component)

open Classical in
def write (u : A.Hom B) (n : ℕ) (x : A.W n) : B.W n :=
  fun b => if e : b ∈ Set.range (u.app n) then x e.choose else 0

include h in
lemma write_in (x : A.W n) (a : A.obj n) : write u n x (u.app n a) = x a := by
  let e : u.app n a ∈ Set.range (u.app n) := ⟨a,rfl⟩
  rw [write,dite_eq_left e]
  exact congrArg x (h.inj _ e.choose_spec)

lemma write_out (x : A.W n) (b : B.obj n) (hb : b ∉ Set.range (u.app n)) :
    write u n x b = 0 := by rw [write,dite_eq_right hb]

include h in
def extend (n : ℕ) : A.W n →ₗ[ℚ] B.W n where
  toFun := write u n
  map_add' x y := by
    funext b
    rw [Pi.add_apply]
    by_cases hb : b ∈ Set.range (u.app n)
    · obtain ⟨a,rfl⟩ := hb
      rw [h.write_in,h.write_in,h.write_in]
      rfl
    · rw [write_out _ _ hb,write_out _ _ hb,write_out _ _ hb,add_zero]
  map_smul' c x := by
    funext b
    rw [Pi.smul_apply]
    by_cases hb : b ∈ Set.range (u.app n)
    · obtain ⟨a,rfl⟩ := hb
      rw [h.write_in,h.write_in]
      rfl
    · rw [write_out _ _ hb,write_out _ _ hb,smul_zero]

lemma extend_in (x : A.W n) (a : A.obj n) : h.extend n x (u.app n a) = x a := h.write_in x a

lemma extend_out (x : A.W n) (b : B.obj n) (hb : b ∉ Set.range (u.app n)) :
    h.extend n x b = 0 := write_out x b hb

lemma extend_d (x : A.W n) : B.d n (h.extend n x) = h.extend (n+1) (A.d n x) := by
  funext b
  rw [d_apply]
  by_cases hb : b ∈ Set.range (u.app (n+1))
  · obtain ⟨a,rfl⟩ := hb
    rw [h.extend_in,d_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← u.natural,h.extend_in]
  · rw [h.extend_out _ _ hb]
    apply Finset.sum_eq_zero
    intro i _
    rw [h.extend_out _ _ (fun he => hb (h.closed b _ he)),smul_zero]

def extendZ (n : ℕ) : A.Z n →ₗ[ℚ] B.Z n :=
  ((h.extend n).comp (A.Z n).subtype).codRestrict _ (by
    intro x
    change B.d n (h.extend n x.val) = 0
    erw [h.extend_d,show A.d n x.val = 0 from x.property,map_zero])

def extendH (n : ℕ) : A.H n →ₗ[ℚ] B.H n :=
  (A.D.boundaries n _).mapQ (B.D.boundaries n _) (h.extendZ n) (by
    cases n with
    | zero => rw [CochainData.boundaries]; exact bot_le
    | succ n =>
      intro x hx
      obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
      exact ⟨h.extend n z,Subtype.ext (h.extend_d z)⟩)

lemma extendH_cls (x : A.Z n) : h.extendH n (cls x) = cls (h.extendZ n x) := rfl

lemma restrict_extend (x : A.H n) : u.pullH n (h.extendH n x) = x := by
  obtain ⟨z,rfl⟩ := A.D.onto n _ x
  exact congrArg (cls (A := A) (n := n))
    (Subtype.ext (funext fun a => h.extend_in z.val a))

variable {v : A'.Hom B'} (k : v.Component) (f : A.Hom A') (g : B.Hom B')
    (hc : g.comp u = v.comp f)
    (hr : ∀ n (b : B.obj n), g.app n b ∈ Set.range (v.app n) → b ∈ Set.range (u.app n))

include hc in
lemma restriction (x : B'.H n) :
    u.pullH n (g.pullH n x) = f.pullH n (v.pullH n x) := by
  obtain ⟨z,rfl⟩ := B'.D.onto n _ x
  exact congrArg (cls (A := A) (n := n)) (Subtype.ext
    (funext fun a => congrArg z.val (congrArg (fun q => q.app n a) hc)))

include hc hr in
lemma extension (x : A'.H n) :
    g.pullH n (k.extendH n x) = h.extendH n (f.pullH n x) := by
  obtain ⟨z,rfl⟩ := A'.D.onto n _ x
  apply congrArg (cls (A := B) (n := n))
  apply Subtype.ext
  funext b
  change k.extend n z.val (g.app n b) = h.extend n (f.pullZ n z).val b
  by_cases hb : b ∈ Set.range (u.app n)
  · obtain ⟨a,rfl⟩ := hb
    have e : g.app n (u.app n a) = v.app n (f.app n a) :=
      congrArg (fun q => q.app n a) hc
    erw [e,k.extend_in,h.extend_in]
    rfl
  · erw [k.extend_out _ _ (fun he => hb (hr _ _ he)),h.extend_out _ _ hb]

include h k hc hr in
theorem bijective (n : ℕ) (bg : Function.Bijective (g.pullH n)) : Function.Bijective (f.pullH n) := by
  constructor
  · intro x y he
    have e : k.extendH n x = k.extendH n y := bg.1 (by
      rw [h.extension k f g hc hr,h.extension k f g hc hr,he])
    rw [←k.restrict_extend x,←k.restrict_extend y,e]
  · intro x
    obtain ⟨y,hy⟩ := bg.2 (h.extendH n x)
    refine ⟨v.pullH n y,?_⟩
    rw [←restriction f g hc,hy,h.restrict_extend]

end Component
end Hom
end Monodromy.PL.Shape
