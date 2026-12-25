module

public import ArbitraryMonodromy.BarEvaluate

/-! Specialization over the algebra of a point. -/
@[expose] public section

noncomputable section
namespace Monodromy.PL.Bar
open Module
variable {M A B C : DGA ℚ} {n i j l r s : ℕ}

namespace Extension
variable (E : Extension M) (I : Frame E.F) (f : M.Hom A)


variable (hr : M.Reduced) (hf : ∀ i, 0 < i → ∀ x, f.map i x = 0)

def scalar (hr : M.Reduced) (hf : ∀ i, 0 < i → ∀ x, f.map i x = 0) : M.Hom A.seed where
  map i := (f.map i).codRestrict (DGA.Seed.part A i) (by
    intro x
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := hr.degreeZero x
      rw [map_smul,f.map_unit]
      exact Submodule.smul_mem _ _ (DGA.Seed.unit_mem A)
    | succ i => rw [hf _ (by omega)]; exact Submodule.zero_mem _)
  map_d i x := Subtype.ext ((f.map_d i x).trans
    (DGA.Seed.closed A (i:=i) ⟨f.map i x,by
      cases i with
      | zero =>
        obtain ⟨c,rfl⟩ := hr.degreeZero x
        rw [map_smul,f.map_unit]
        exact Submodule.smul_mem _ _ (DGA.Seed.unit_mem A)
      | succ i => rw [hf _ (by omega)]; exact Submodule.zero_mem _⟩))
  map_unit := Subtype.ext f.map_unit
  map_mul _ _ _ e x y := Subtype.ext (f.map_mul _ _ _ e x y)

def includeF (A : DGA ℚ) (n : ℕ) : E.F.obj n →ₗ[ℚ] I.Pack A n :=
  I.put A (Nat.zero_add _) A.unit

include hr hf in
lemma d_includeF (y : E.F.obj n) : E.diff I f n (E.includeF I A n y) = 0 := by
  rw [includeF,diff_put,A.closed,LinearMap.map_zero₂,zero_add,pow_zero,one_smul]
  let L := E.push I f (Nat.zero_add (n+1)) A.unit
  suffices hh : E.positive (n+1) ≤ LinearMap.ker L from hh (E.triangular hr y)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,e,hp,u,v,rfl⟩
  unfold L
  rw [SetLike.mem_coe,LinearMap.mem_ker,push_μ,hf _ (by omega),map_zero,LinearMap.map_zero₂]

def fibreIn (hr : M.Reduced) (hf : ∀ i, 0 < i → ∀ x, f.map i x = 0) :
    (co E.F).Map (E.space I f) where
  app := E.includeF I A
  comm n x := by
    change E.F.obj n at x
    change E.includeF I A _ (E.F.d n x) = E.diff I f n (E.includeF I A n x)
    rw [E.zero_d,map_zero,E.d_includeF I f hr hf]

theorem include_bij (hn : A.unit ≠ 0) (n : ℕ) :
    Function.Bijective (E.includeF I A.seed n) := by
  constructor
  · intro y z he
    apply (I.b n).repr.injective
    ext a
    have e := congrArg (fun x => I.pr A.seed (Nat.zero_add n) a x) he
    change I.put A.seed (Nat.zero_add n) A.seed.unit y 0 n ⟨Nat.zero_add n⟩ a = I.put A.seed (Nat.zero_add n) A.seed.unit z 0 n ⟨Nat.zero_add n⟩ a at e
    rw [Frame.put_same,Frame.put_same] at e
    exact smul_left_injective ℚ (show A.seed.unit ≠ 0 from
      fun h => hn (congrArg Subtype.val h)) e
  · intro x
    rw [← LinearMap.mem_range]
    apply Frame.Below.expand (x:=x) (k:=n+1) (fun i j e l => by omega)
    intro i j e _ a y
    cases i with
    | zero =>
      obtain rfl : j = n := by omega
      obtain ⟨c,rfl⟩ := A.seed_reduced.degreeZero a
      rw [LinearMap.map_smul₂]
      exact Submodule.smul_mem _ c ⟨y,rfl⟩
    | succ i =>
      rw [A.seed_pos (by omega) a,LinearMap.map_zero₂]
      exact Submodule.zero_mem _

include hf hr in
lemma fibre_quasi (hn : A.unit ≠ 0) (ha : A.seedMap.QuasiIso) :
    (E.fibreIn I f hr hf).Quasi := by
  let s := scalar f hr hf
  let u := E.fibreIn I s hr (fun i hi _ => A.seed_pos hi _)
  let t := E.res I s A.seedMap (t:=f) (fun _ _ => rfl)
  have hu : u.Quasi := u.quasi_bij (E.include_bij I hn)
  have ht : t.Quasi := E.res_quasi I s hr A.seedMap (t:=f) (fun _ _ => rfl)
    ((chain_iff _).mpr ha)
  have he : E.fibreIn I f hr hf = t.comp u := by
    have extm {X Y : Cx} {a b : X.Map Y} (h : ∀ n, a.app n = b.app n) : a = b := by
      cases a; cases b; congr; exact funext h
    apply extm
    intro n
    apply LinearMap.ext
    intro y
    change E.F.obj n at y
    change I.put A (Nat.zero_add n) A.unit y = I.map A.seedMap n (I.put A.seed (Nat.zero_add n) A.seed.unit y)
    rw [Frame.map_put,A.seedMap.map_unit]
  rw [he]
  exact ht.comp hu

theorem on_fibre (u : A.Hom B) (v : E.P.Hom B)
    (c : ∀ i x, v.map i (E.ι.map i x) = u.map i (f.map i x))
    (hr : M.Reduced) (hf : ∀ i, 0 < i → ∀ x, f.map i x = 0)
    (hn : A.unit ≠ 0) (ha : A.seedMap.QuasiIso) (h : (E.evaluate I f u v c).Quasi) :
    ∃ r : E.F.Hom B, r.QuasiIso := by
  let w := (E.evaluate I f u v c).comp (E.fibreIn I f hr hf)
  let W : ∀ i, E.F.obj i →ₗ[ℚ] B.obj i := w.app
  have hw (i : ℕ) (x : E.F.obj i) : W i x = v.map i (E.lift.map i x) := by
    change E.ev I u v i (I.put A (Nat.zero_add _) A.unit x) = _
    rw [ev_put,u.map_unit,B.one_mul]
  let r : E.F.Hom B := {
    map := W
    map_d := w.comm
    map_unit := by rw [hw,E.lift.map_unit,v.map_unit]
    map_mul i j n e x y := by rw [hw,hw,hw,E.lift.map_mul,v.map_mul] }
  exact ⟨r,(chain_iff r).mp (h.comp (E.fibre_quasi I f hr hf hn ha))⟩

end Extension
end Monodromy.PL.Bar
