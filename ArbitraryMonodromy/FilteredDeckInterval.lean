module

public import ArbitraryMonodromy.FilteredDeckRead
public import ArbitraryMonodromy.SingularSemiPrism

@[expose] public section

/-! The simplicial cylinder and the prism homotopy on its cohomology.
Endpoint evaluation on compatible rational forms is a quasi-isomorphism. -/

noncomputable section
namespace Monodromy.PL.Shape
open Singular LocalSystems.SimplexData Singular.Prism

def interval (A : Shape) : Shape where
  obj n := (Fin (n+1) →o Fin 2) × A.obj n
  face s f := (s.1.comp f,A.face s.2 f)
  face_id _ := Prod.ext rfl (A.face_id _)
  face_comp _ _ _ := Prod.ext rfl (A.face_comp _ _ _)

def endAt (A : Shape) (t : Fin 2) : A.Hom A.interval where
  app _ s := (OrderHom.const _ t,s)
  natural _ _ := rfl

def project (A : Shape) : A.interval.Hom A where
  app _ s := s.2
  natural _ _ := rfl

lemma project_end (A : Shape) (t : Fin 2) :
    A.project.comp (A.endAt t) = Hom.id A := rfl

def prism (A : Shape) :
    Semi.PrismData (A.endAt 0).semiMap (A.endAt 1).semiMap where
  cell {n} x i := (time n i,A.face x (space n i))
  left {n} x i j hi hj := Prod.ext (time_left hi hj)
    ((A.face_comp x _ _).trans ((congrArg (A.face x) (space_left hi hj)).trans
      (A.face_comp x _ _).symm))
  right {n} x i j hi hj := Prod.ext (time_right hi hj)
    ((A.face_comp x _ _).trans ((congrArg (A.face x) (space_right hi hj)).trans
      (A.face_comp x _ _).symm))
  middle {n} x i hi := Prod.ext (time_middle n i)
    ((A.face_comp x _ _).trans ((congrArg (A.face x)
      ((space_middle hi.le (Nat.le_succ i) le_rfl).trans
        (space_middle hi le_rfl (by omega)).symm)).trans (A.face_comp x _ _).symm))
  start {n} x := Prod.ext (time_start n)
    ((A.face_comp x _ _).trans ((congrArg (A.face x)
      (space_middle (Nat.zero_le n) le_rfl (by omega))).trans (A.face_id _)))
  stop {n} x := Prod.ext (time_end n)
    ((A.face_comp x _ _).trans ((congrArg (A.face x)
      (space_middle (le_refl n) (Nat.le_succ _) le_rfl)).trans (A.face_id _)))

lemma endAt_same (A : Shape) (n : ℕ) :
    (A.endAt 0).pull.mapH n = (A.endAt 1).pull.mapH n := by
  have he : (A.endAt 0).pullH n = (A.endAt 1).pullH n :=
    A.theory.homotopy A.interval.theory A.prism n
  apply LinearMap.ext
  intro x
  apply (A.equiv n).injective
  rw [Hom.equiv_pull,Hom.equiv_pull,he]

theorem homotopy {A B : Shape} (h : A.interval.Hom B) (n : ℕ) :
    (h.comp (A.endAt 0)).pull.mapH n = (h.comp (A.endAt 1)).pull.mapH n := by
  rw [Hom.pull_comp,Hom.pull_comp,DGA.Hom.mapH_comp,DGA.Hom.mapH_comp,A.endAt_same]

def contract (A : Shape) : A.interval.interval.Hom A.interval where
  app _ s := (s.1 ⊓ s.2.1,s.2.2)
  natural _ _ := rfl

lemma contract_zero (A : Shape) :
    A.contract.comp (A.interval.endAt 0) = (A.endAt 0).comp A.project := by
  apply Hom.ext
  intro n x
  refine Prod.ext ?_ rfl
  apply OrderHom.ext
  funext i
  exact min_eq_left (Fin.zero_le _)

lemma contract_one (A : Shape) :
    A.contract.comp (A.interval.endAt 1) = Hom.id A.interval := by
  apply Hom.ext
  intro n x
  refine Prod.ext ?_ rfl
  apply OrderHom.ext
  funext i
  exact min_eq_right (show x.1 i ≤ 1 by omega)

theorem endAt_quasi_zero (A : Shape) : (A.endAt 0).pull.QuasiIso := by
  intro n
  have h := homotopy A.contract n
  rw [contract_zero,contract_one,Hom.pull_comp,DGA.Hom.mapH_comp,
    Hom.pull_id,DGA.Hom.mapH_id] at h
  have e := congrArg (fun f => f.pull.mapH n) (project_end A 0)
  rw [Hom.pull_comp,DGA.Hom.mapH_comp,Hom.pull_id,DGA.Hom.mapH_id] at e
  exact Function.bijective_iff_has_inverse.mpr
    ⟨A.project.pull.mapH n,DFunLike.congr_fun h,DFunLike.congr_fun e⟩

theorem endAt_quasi_one (A : Shape) : (A.endAt 1).pull.QuasiIso := by
  intro n
  rw [← A.endAt_same]
  exact endAt_quasi_zero A n

end Monodromy.PL.Shape
