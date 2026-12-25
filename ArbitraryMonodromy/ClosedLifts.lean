module

public import ArbitraryMonodromy.ClosedTower
public import ArbitraryMonodromy.FilteredHirschNormal

@[expose] public section

/-! A map from an odd extension is determined by the base map and a primitive. -/

noncomputable section
namespace Monodromy.PL.Closed
open MvPolynomial
open scoped DirectSum
variable {ι : Type} {w : ι → ℕ} {n i j l : ℕ}
local notation "S" => MvPolynomial ι ℚ

variable {A C : DGA ℚ} (z : A.Z (n+1)) (a : A.Hom C)
open DGA

def specify (y : C.obj n) (hy : C.d n y = a.map _ z.val) : (DGA.single z).Test where
  T := C
  base := a
  image := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight y
  differential := by
    intro c
    change ℚ at c
    change C.d n ((c:ℚ) • y) = a.map _ ((c:ℚ) • z.val)
    rw [map_smul,map_smul,hy]

def extend (y : C.obj n) (hy : C.d n y = a.map _ z.val) :
    (Hirsch.E z).Hom C := (specify z a y hy).lift

lemma extend_incl (y : C.obj n) (hy : C.d n y = a.map _ z.val) (i : ℕ) (x : A.obj i) :
    (extend z a y hy).map i ((Hirsch.ι z).map i x) = a.map i x := rfl

lemma extend_ε (y : C.obj n) (hy : C.d n y = a.map _ z.val) :
    (extend z a y hy).map n (Hirsch.ε z) = y := one_smul ℚ y

theorem agree (u v : (Hirsch.E z).Hom C)
    (base : ∀ i x, u.map i ((Hirsch.ι z).map i x) = v.map i ((Hirsch.ι z).map i x))
    (generator : u.map n (Hirsch.ε z) = v.map n (Hirsch.ε z)) :
    ∀ i x, u.map i x = v.map i x := by
  intro i x
  induction i,x using (DGA.single z).induction with
  | base i x => exact base i x
  | gen c =>
    change ℚ at c
    have he : (DGA.single z).generator c = c • Hirsch.ε z :=
      (congrArg (DGA.single z).generator (show c = c • (1:ℚ) by simp)).trans
        (map_smul (DGA.single z).generator c (1:ℚ))
    rw [he,map_smul,map_smul,generator]
  | add i x y hx hy => rw [map_add,map_add,hx,hy]
  | smul i c x hx => rw [map_smul,map_smul,hx]
  | mul i j l e x y hx hy => rw [u.map_mul,v.map_mul,hx,hy]

end Monodromy.PL.Closed

