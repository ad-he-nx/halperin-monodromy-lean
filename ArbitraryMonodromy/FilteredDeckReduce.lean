module

public import ArbitraryMonodromy.FilteredDeckTransfer
public import ArbitraryMonodromy.FilteredDeckStandard
public import ArbitraryMonodromy.RationalLift

@[expose] public section

/-! A minimal model map may be chosen to vanish on the entire simplicial
point over a chosen vertex in positive degrees. This includes all
degeneracies of the vertex. -/

noncomputable section
namespace Monodromy.PL
open DGA

namespace DGA.Pullback
variable {k : Type} [Field k] {B C : DGA k} (p : B.Hom C)
    (s : C.Hom B) (h : ∀ i x, p.map i (s.map i x) = x)
    (hc : C.SimplyConnected) (hv : ∀ i : ℕ, Subsingleton (C.H (i+1)))

lemma seed_fst_inj (i : ℕ) : Function.Injective ((fst p C.seedMap).map i) := by
  intro x y he
  apply ext p C.seedMap he
  apply Submodule.subtype_injective (Seed.part C i)
  change C.seedMap.map i _ = C.seedMap.map i _
  rw [← square,← square,he]

lemma seed_fst_zero {i : ℕ} (x : (algebra p C.seedMap).obj (i+1)) :
    p.map (i+1) ((fst p C.seedMap).map _ x) = 0 := by
  rw [square,C.seed_pos (Nat.succ_pos i) ((snd p C.seedMap).map _ x),map_zero]

include h hc hv in
theorem seed_fst : (fst p C.seedMap).QuasiIso := by
  let A := algebra p C.seedMap
  let a := fst p C.seedMap
  have pairZero {i : ℕ} (x : B.obj i) (hx : p.map i x = 0) : ∃ y, a.map i y = x :=
    ⟨pair p C.seedMap x 0 (hx.trans (map_zero _).symm),rfl⟩
  have closed {i : ℕ} (y : A.obj i) (hy : B.d i (a.map i y) = 0) : A.d i y = 0 :=
    seed_fst_inj p _ (by rw [Hom.map_d, map_zero]; exact hy)
  intro i
  constructor
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv'
    obtain ⟨z,rfl⟩ := A.onto i v
    rw [Hom.mapH_toH] at hv'
    cases i with
    | zero =>
      have hz : a.map 0 z.val = 0 :=
        congrArg Subtype.val (B.zero_injective (hv'.trans (map_zero _).symm))
      have he : z = 0 := Subtype.ext (seed_fst_inj p _ (hz.trans (map_zero _).symm))
      rw [he,map_zero]
    | succ i =>
      obtain ⟨x,hx⟩ := (B.zero_iff _).mp hv'
      change B.d i x = a.map _ z.val at hx
      have hy : C.d i (p.map i x) = 0 := by
        rw [← p.map_d,hx]
        exact seed_fst_zero p _
      obtain ⟨y,ey⟩ := pairZero (x - s.map i (p.map i x)) (by rw [map_sub,h,sub_self])
      refine (A.zero_iff z).mpr ⟨y,seed_fst_inj p _ ?_⟩
      change a.map _ (A.d i y) = a.map _ z.val
      rw [a.map_d,ey,map_sub,←s.map_d,hy,map_zero,sub_zero,hx]
  · intro v
    obtain ⟨x,rfl⟩ := B.onto i v
    cases i with
    | zero =>
      obtain ⟨c,hc'⟩ := hc.constants (p.mapZ 0 x)
      rw [Hom.mapZ_val] at hc'
      have hm : p.map 0 x.val ∈ Seed.part C 0 := hc'.symm ▸
        Submodule.smul_mem _ c (Seed.unit_mem C)
      let y : A.obj 0 := pair p C.seedMap x.val ⟨_,hm⟩ rfl
      exact ⟨A.toH 0 ⟨y,closed y (B.closed_of_mem x)⟩,rfl⟩
    | succ i =>
      obtain ⟨u,hu⟩ := (C.zero_iff (p.mapZ (i+1) x)).mp ((hv i).allEq _ _)
      rw [Hom.mapZ_val] at hu
      obtain ⟨y,ey⟩ := pairZero (x.val - B.d i (s.map i u)) (by
        rw [map_sub,p.map_d,h,hu,sub_self])
      let z : A.Z (i+1) := ⟨y,closed y (by rw [ey,map_sub,B.closed_of_mem,B.dd,sub_zero])⟩
      refine ⟨A.toH _ z,?_⟩
      rw [Hom.mapH_toH,← sub_eq_zero,←map_sub]
      refine (B.zero_iff _).mpr ⟨-s.map i u,?_⟩
      change B.d i _ = a.map _ y - x.val
      rw [map_neg,ey]
      abel

end DGA.Pullback

namespace Shape
variable (S : Shape) (v : S.obj 0)

def point : S.Hom (standard 0) where
  app _ _ := OrderHom.const _ 0
  natural _ _ := rfl

lemma point_cell : S.point.comp (S.cell v) = Hom.id (standard 0) := by
  apply Hom.ext
  intro p s
  apply OrderHom.ext
  funext i
  exact Fin.ext (by omega)

theorem reduced_quasi (hc : S.forms.SimplyConnected) :
    ∃ f : (Minimal.limit S.forms).Hom S.forms, f.QuasiIso ∧
      (∀ i : ℕ, 0 < i → ∀ x, (S.cell v).pull.map i (f.map i x) = 0) ∧
      ∀ i, f.mapH i = (Minimal.projection S.forms).mapH i := by
  have h (i : ℕ) (x : (standard 0).forms.obj i) :
      (S.cell v).pull.map i (S.point.pull.map i x) = x :=
    congrArg (fun f => f.pull.map i x) (S.point_cell v)
  have q := Pullback.seed_fst (S.cell v).pull S.point.pull h (standard_connected 0)
    (standard_vanish 0)
  obtain ⟨g,hg,he⟩ := S.lift_to_forms (Minimal.cofibrant S.forms hc.unit_ne) q
    (Minimal.quasiIso S.forms hc)
  let a := Pullback.fst (S.cell v).pull (standard 0).forms.seedMap
  refine ⟨a.comp g,?_,?_,?_⟩
  · intro i
    rw [DGA.Hom.mapH_comp]
    exact (q i).comp (hg i)
  · intro i hi x
    cases i with
    | zero => omega
    | succ i => exact Pullback.seed_fst_zero (S.cell v).pull (g.map _ x)
  · intro i
    rw [DGA.Hom.mapH_comp]
    exact LinearMap.ext (he i)

end Shape
end Monodromy.PL
