module

public import ArbitraryMonodromy.FilteredTorusSeparate

@[expose] public section

/-! Splitting the Mayer–Vietoris sequence of the product with the
circle. The second summand is the image of the connecting map and
its inclusion is cup multiplication by a degree-one generator. -/

noncomputable section
namespace Monodromy.Singular.Torus
open Fib MappingTorus
variable {k : Type} [Field k] {n i j : ℕ}
variable {X Y S : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
    {π : C(Y,S)} {r : C(Y,X)}

theorem Split.inj (h : Split π r) (s : S) (k : Type) [Field k] (i : ℕ) :
    Function.Injective (mapH k r i) := by
  let f : C(X,Y) := ⟨fun x => h.put (s,x),
    h.put.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have he : r.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => h.second s x
  intro x y e
  have hz := congrArg (mapH k f i) e
  rw [map_comp,map_comp,he] at hz
  unfold mapH at hz
  rwa [induce_id] at hz

variable {A B : Set S} (ha : IsOpen A) (hb : IsOpen B) (cover : A ∪ B = Set.univ)
    (s : Separate (A ∩ B : Set S)) (h : Split π r)

include ha hb cover in
theorem liftCover (k : Type) [Field k] (π : C(Y,S)) : MV.Acyclic k (π ⁻¹' A) (π ⁻¹' B) :=
  MV.acyclic k (ha.preimage π.continuous) (hb.preimage π.continuous)
    (by rw [← Set.preimage_union,cover,Set.preimage_univ])

lemma first_diff (π : C(Y,S)) (r : C(Y,X)) (A B : Set S) (a b : H k X n) :
    MV.difference k (π ⁻¹' A) (π ⁻¹' B) n
      (mapH k (snd π r A) n a,mapH k (snd π r B) n b) =
    mapH k (snd π r (A ∩ B)) n (a-b) := by
  rw [MV.difference_apply]
  dsimp only
  rw [map_comp,map_comp,map_sub]
  rfl

variable [ContractibleSpace A] [ContractibleSpace B]

include h in
lemma kernel (w : H k (π ⁻¹' (A ∩ B)) n) :
    MV.connecting (liftCover ha hb cover k π) n w = 0 ↔
      ∃ z, mapH k (snd π r (A ∩ B)) n z = w := by
  erw [MV.exact_difference (liftCover ha hb cover k π) n w]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨x,rfl⟩ := ((h.restrict A).bijective k n).2 a
    obtain ⟨y,rfl⟩ := ((h.restrict B).bijective k n).2 b
    exact ⟨x-y,(first_diff π r A B x y).symm⟩
  · rintro ⟨z,rfl⟩
    refine ⟨(mapH k (snd π r A) n z,mapH k (snd π r B) n 0),?_⟩
    rw [first_diff,sub_zero]

include s h ha hb cover in
lemma diagonal (z : H k Y n) :
    ∃ x, MV.restrictH k (π ⁻¹' A) (π ⁻¹' B) n z =
      MV.restrictH k (π ⁻¹' A) (π ⁻¹' B) n (mapH k r n x) := by
  obtain ⟨x,hx⟩ := ((h.restrict A).bijective k n).2 (mapH k (MV.inc (π ⁻¹' A)) n z)
  obtain ⟨y,hy⟩ := ((h.restrict B).bijective k n).2 (mapH k (MV.inc (π ⁻¹' B)) n z)
  have he : MV.difference k (π ⁻¹' A) (π ⁻¹' B) n
      (mapH k (snd π r A) n x,mapH k (snd π r B) n y) = 0 :=
    (MV.exact_restrict (liftCover ha hb cover k π) n _).mpr ⟨z,Prod.ext hx.symm hy.symm⟩
  rw [first_diff] at he
  have := s.left
  let c : ↥(A ∩ B : Set S) := (Classical.arbitrary s.A).val
  have hxy : x = y := sub_eq_zero.mp
    ((h.restrict (A ∩ B)).inj c k n (he.trans (map_zero _).symm))
  subst y
  refine ⟨x,Prod.ext ?_ ?_⟩
  · exact hx.symm.trans (map_comp _ _ _).symm
  · exact hy.symm.trans (map_comp _ _ _).symm

def extra (k : Type) [Field k] (π : C(Y,S)) (r : C(Y,X)) (n : ℕ) :
    H k X n →ₗ[k] H k Y (n+1) :=
  (MV.connecting (liftCover ha hb cover k π) n).comp
    (s.cross (proj π (A ∩ B)) (snd π r (A ∩ B)) n)

include h in
lemma extra_inj (x : H k X n) (hx : extra ha hb cover s k π r n x = 0) : x = 0 := by
  obtain ⟨y,hy⟩ := (kernel ha hb cover h _).mp hx
  exact s.cross_eq (h.restrict (A ∩ B)) x y hy.symm

include h in
theorem decomposition (k : Type) [Field k] (n : ℕ) :
    Function.Bijective ((mapH k r (n+1)).coprod (extra ha hb cover s k π r n)) := by
  let L := MV.restrictH k (π ⁻¹' A) (π ⁻¹' B) (n+1)
  let d := MV.connecting (liftCover ha hb cover k π) n
  let T := extra ha hb cover s k π r n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    change mapH k r _ x + T y = 0 at he
    have hz : L (T y) = 0 :=
      (MV.exact_connecting (liftCover ha hb cover k π) n _).mpr ⟨_,rfl⟩
    have h₀ : L (mapH k r _ x) = 0 := by
      have hh := congrArg L he
      rwa [map_add,hz,add_zero,map_zero] at hh
    have hx : x = 0 := ((h.restrict A).bijective k (n+1)).1
      ((map_comp (MV.inc (π ⁻¹' A)) r x).symm.trans
        ((congrArg Prod.fst h₀).trans (map_zero _).symm))
    rw [hx,map_zero,zero_add] at he
    exact Prod.ext hx (extra_inj ha hb cover s h _ he)
  · intro z
    obtain ⟨x,hx⟩ := diagonal ha hb cover s h z
    obtain ⟨w,hw⟩ := (MV.exact_connecting (liftCover ha hb cover k π) n
      (z - mapH k r (n+1) x)).mp (by rw [map_sub,hx,sub_self])
    obtain ⟨u,v,huv⟩ := s.split (h.restrict (A ∩ B)) w
    have hu : d (mapH k (snd π r (A ∩ B)) n u) = 0 :=
      (kernel ha hb cover h _).mpr ⟨u,rfl⟩
    change d w = _ at hw
    erw [huv,map_add,hu,zero_add] at hw
    refine ⟨(x,v),?_⟩
    exact (congrArg (mapH k r (n+1) x + ·) hw).trans (add_sub_cancel _ _)

omit [ContractibleSpace A] [ContractibleSpace B] in
lemma extra_cup (π : C(Y,S)) (r : C(Y,X)) (x : H k X n) :
    extra ha hb cover s k π r n x =
      scalarProduct (show 1+n=n+1 by omega)
        (mapH k π 1 (MV.connecting (MV.acyclic k ha hb cover) 0 (s.indicator k)))
        (mapH k r n x) := by
  have he := MV.connecting_natural π (U:=A) (V:=B)
    (S:=π ⁻¹' A) (T:=π ⁻¹' B) (fun _ hx => hx) (fun _ hx => hx)
    (MV.acyclic k ha hb cover) (liftCover ha hb cover k π) (s.indicator k)
  rw [← he,← MV.connecting_cup,map_comp]
  rfl

lemma extra_generator_ne (k : Type) [Field k] :
    MV.connecting (MV.acyclic k ha hb cover) 0 (s.indicator k) ≠ 0 := by
  intro h₀
  obtain ⟨c,hc⟩ := (MV.connecting_zero _ _).mp h₀
  exact s.not_scalar c hc

end Monodromy.Singular.Torus
