module

public import ArbitraryMonodromy.FilteredMinimalRigidity
public import ArbitraryMonodromy.ClosedModel

@[expose] public section

/-! A polynomial presentation of the cohomology lifts along any
quasi-isomorphism. Consequently a pure tower model admits a
quasi-isomorphism to the canonical minimal model. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial DGA
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ
variable {A B C : DGA ℚ} {hw : ∀ a, Even (w a)} {f : (free hw).Hom A}
  {g : (free hw).Hom B} {I : Ideal (MvPolynomial ι ℚ)}
  {L : List (MvPolynomial ι ℚ)}

lemma classes_agree {g : (free hw).Hom A} (h : ∀ a, cls f (w a) (variableOf w a) = cls g (w a) (variableOf w a))
    (p : Poly w n) : cls f n p = cls g n p := by
  refine polynomial_induction w (fun n p hp =>
    cls f n ⟨p,hp⟩ = cls g n ⟨p,hp⟩) ?_ (fun a _ => h a) ?_ ?_ ?_ p.val p.property
  · intro r hr
    have he : (⟨MvPolynomial.C r,hr⟩ : Poly w 0) =
        r • (⟨1,isWeightedHomogeneous_one ℚ w⟩ : Poly w 0) :=
      Subtype.ext (show MvPolynomial.C r = r • (1 : S) by rw [Algebra.smul_def,_root_.mul_one]; rfl)
    rw [he,map_smul,map_smul,cls_unit,cls_unit]
  · intro n h
    change cls f n 0 = cls g n 0
    rw [map_zero,map_zero]
  · intro n a b ha hb ia ib
    change cls f n ((⟨a,ha⟩ : Poly w n)+⟨b,hb⟩) = cls g n ((⟨a,ha⟩ : Poly w n)+⟨b,hb⟩)
    rw [map_add,map_add,ia,ib]
  · intro i j a b ha hb ia ib
    change cls f _ (product w rfl (⟨a,ha⟩ : Poly w i) (⟨b,hb⟩ : Poly w j)) =
      cls g _ (product w rfl (⟨a,ha⟩ : Poly w i) (⟨b,hb⟩ : Poly w j))
    rw [cls_prod,cls_prod,ia,ib]

lemma Presents.pull (h : Presents f I) (q : B.Hom A) (hq : q.QuasiIso) :
    ∃ g : (free hw).Hom B, Presents g I ∧
      ∀ n (p : Poly w n), q.mapH n (cls g n p) = cls f n p := by
  choose x hx using fun a => (hq (w a)).2 (cls f (w a) (variableOf w a))
  choose z hz using fun a => B.onto (w a) (x a)
  let g := realize B hw z
  have he (n : ℕ) (p : Poly w n) : q.mapH n (cls g n p) = cls f n p := by
    refine classes_agree (f:=q.comp g) (g:=f) ?_ p
    intro a
    have hgen : image g (w a) (variableOf w a) = z a := Subtype.ext (realize_X B hw z a)
    rw [cls_comp,cls,LinearMap.comp_apply,hgen,hz,hx]
  refine ⟨g,⟨?_,?_⟩,he⟩
  · intro n x
    obtain ⟨p,hp⟩ := h.onto n (q.mapH n x)
    exact ⟨p,(hq n).1 ((he n p).trans hp)⟩
  · intro n p
    rw [← map_eq_zero_iff (q.mapH n) (hq n).1,he,h.exact_ideal]

lemma Presents.push (h : Presents f I) (q : A.Hom B) (hq : q.QuasiIso) :
    Presents (q.comp f) I where
  onto n x := by
    obtain ⟨y,rfl⟩ := (hq n).2 x
    obtain ⟨p,rfl⟩ := h.onto n y
    exact ⟨p,rfl⟩
  exact_ideal {n} p := by
    rw [cls_comp,map_eq_zero_iff _ (hq n).1,h.exact_ideal]

theorem Tower.compare (T : Tower (DGA.Hom.id (free hw)) L g)
    (hg : Presents g (Ideal.ofList L)) (b : B.Hom A) (hb : b.QuasiIso)
    (c : C.Hom A) (hc : c.QuasiIso) :
    ∃ u : B.Hom C, u.QuasiIso ∧
      ∀ n x, c.mapH n (u.mapH n x) = b.mapH n x := by
  obtain ⟨a,ha,he⟩ := (hg.push b hb).pull c hc
  obtain ⟨u,hu,hu'⟩ := T.quasi hg ha
  refine ⟨u,hu,fun n x => ?_⟩
  obtain ⟨p,rfl⟩ := hg.onto n x
  rw [hu',he,cls_comp]

theorem Tower.canonical (T : Tower (DGA.Hom.id (free hw)) L g)
    (hg : Presents g (Ideal.ofList L)) (b : B.Hom A) (hb : b.QuasiIso)
    (a : A.SimplyConnected) (r : B.Reduced) (m : B.MinimalDifferential) :
    ∃ u : B.Hom (DGA.Minimal.limit A), (∀ n, Function.Bijective (u.map n)) ∧
      ∀ n x, (DGA.Minimal.projection A).mapH n (u.mapH n x) = b.mapH n x := by
  obtain ⟨u,hu,he⟩ := T.compare hg b hb _ (DGA.Minimal.quasiIso A a)
  exact ⟨u,u.rigidity hu r m (DGA.Minimal.limit_reduced A) (DGA.Minimal.limit_minimal A)
    (DGA.Minimal.gradedFree A a.unit_ne),he⟩

end Monodromy.PL.Closed
