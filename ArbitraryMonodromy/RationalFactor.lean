module

public import ArbitraryMonodromy.RationalPullback

@[expose] public section

/-! Factoring through a path algebra replaces a quasi-isomorphism by a surjective one. -/

noncomputable section
namespace Monodromy.PL.DGA.Pullback
variable {k : Type} [Field k] {A B P : DGA k} (a : A.Hom B) (e : P.Hom B)
  (eq : e.QuasiIso) (es : e.Onto) {i : ℕ}

include eq es in
theorem quasi_fst : (fst a e).QuasiIso := by
  intro i
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨z,rfl⟩ := (algebra a e).onto i v
    rw [Hom.mapH_toH] at hv
    cases i with
    | zero =>
      have hx : (fst a e).map 0 z.val = 0 :=
        congrArg Subtype.val (A.zero_injective (hv.trans (map_zero _).symm))
      have hy : (snd a e).map 0 z.val = 0 := e.kernel_closed eq (by intros; omega) _
        (P.closed_of_mem ((snd a e).mapZ 0 z)) (by rw [←square,hx,map_zero])
      have hz : z = 0 := Subtype.ext (ext a e (hx.trans (map_zero _).symm)
        (hy.trans (map_zero _).symm))
      rw [hz,map_zero]
    | succ i =>
      obtain ⟨x,hx⟩ := (A.zero_iff _).mp hv
      rw [Hom.mapZ_val] at hx
      obtain ⟨y,hy,he⟩ := e.solve eq es ((snd a e).map _ z.val)
        (P.closed_of_mem ((snd a e).mapZ _ z)) (a.map i x)
        (by rw [← a.map_d,hx,square])
      exact ((algebra a e).zero_iff _).mpr ⟨pair a e x y he.symm,Subtype.ext (Prod.ext hx hy)⟩
  · intro v
    obtain ⟨x,rfl⟩ := A.onto i v
    obtain ⟨y,hy,he⟩ := e.cycles_onto eq (fun j _ => es j) (a.map i x.val)
      (B.closed_of_mem (a.mapZ _ x))
    exact ⟨(algebra a e).toH i ⟨pair a e x.val y he.symm,
      Subtype.ext (Prod.ext (A.closed_of_mem x) hy)⟩,rfl⟩

lemma square_H (v : (algebra a e).H i) :
    a.mapH i ((fst a e).mapH i v) = e.mapH i ((snd a e).mapH i v) := by
  obtain ⟨z,rfl⟩ := (algebra a e).onto i v
  exact congrArg (B.toH i) (Subtype.ext (square a e z.val))

include eq es in
theorem quasi_snd (aq : a.QuasiIso) : (snd a e).QuasiIso := by
  intro i
  constructor
  · intro x y he
    apply (quasi_fst a e eq es i).1
    apply (aq i).1
    rw [square_H,square_H,he]
  · intro v
    obtain ⟨x,hx⟩ := (aq i).2 (e.mapH i v)
    obtain ⟨z,rfl⟩ := (quasi_fst a e eq es i).2 x
    exact ⟨z,(eq i).1 ((square_H a e z).symm.trans hx)⟩

def replaceMap (t : P.Hom B) := t.comp (snd a e)

include eq es in
theorem replace_quasi (aq : a.QuasiIso) {t : P.Hom B} (tq : t.QuasiIso) :
    (replaceMap a e t).QuasiIso := by
  intro i
  rw [replaceMap,Hom.mapH_comp]
  exact (tq i).comp (quasi_snd a e eq es aq i)

theorem replace_onto (t : P.Hom B)
    (sep : ∀ i (x : B.obj i), ∃ w, e.map i w = 0 ∧ t.map i w = x) :
    (replaceMap a e t).Onto := by
  intro i x
  obtain ⟨w,hw,h⟩ := sep i x
  exact ⟨pair a e 0 w ((map_zero _).trans hw.symm),h⟩

include eq es in
theorem lift {C : DGA k} (cof : C.Cofibrant) (aq : a.QuasiIso)
    {t : P.Hom B} (tq : t.QuasiIso)
    (sep : ∀ i (x : B.obj i), ∃ w, e.map i w = 0 ∧ t.map i w = x)
    (same : ∀ i, e.mapH i = t.mapH i)
    {f : C.Hom B} (fq : f.QuasiIso) :
    ∃ g : C.Hom A, g.QuasiIso ∧ ∀ i x, a.mapH i (g.mapH i x) = f.mapH i x := by
  let p := replaceMap a e t
  have pq := replace_quasi a e eq es aq tq
  obtain ⟨u,hu⟩ := cof p pq (replace_onto a e t sep) f
  have hh (i : ℕ) (v : C.H i) : p.mapH i (u.mapH i v) = f.mapH i v := by
    obtain ⟨z,rfl⟩ := C.onto i v
    exact congrArg (B.toH i) (Subtype.ext (hu i z.val))
  have uq : u.QuasiIso := by
    intro i
    constructor
    · intro x y h
      exact (fq i).1 (by rw [←hh,←hh,h])
    · intro v
      obtain ⟨x,hx⟩ := (fq i).2 (p.mapH i v)
      exact ⟨x,(pq i).1 ((hh _ x).trans hx)⟩
  refine ⟨(fst a e).comp u,?_,?_⟩
  · intro i
    rw [Hom.mapH_comp]
    exact (quasi_fst a e eq es i).comp (uq i)
  intro i x
  rw [Hom.mapH_comp,LinearMap.comp_apply,square_H,same,←hh]
  unfold p replaceMap
  rw [Hom.mapH_comp,LinearMap.comp_apply]

end Monodromy.PL.DGA.Pullback

