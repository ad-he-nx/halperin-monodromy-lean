module

public import ArbitraryMonodromy.FilteredMVNatural
public import ArbitraryMonodromy.DescendScalarCup

@[expose] public section

/-! The Mayer–Vietoris connecting morphism commutes with right
multiplication by a class defined on the whole space. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {U V : Set X} {i j n : ℕ}

namespace Fib

theorem scalarProduct_map (f : C(X,Y)) (e : i+j=n) (x : H k Y i) (y : H k Y j) :
    mapH k f n (scalarProduct e x y) =
      scalarProduct e (mapH k f i x) (mapH k f j y) :=
  preH_cup f (scalarPair k Y) e x y

end Fib

namespace MV

abbrev cross (e : i+j=n) : co k X i →ₗ[k] co k X j →ₗ[k] co k X n :=
  (D k X).cup (scalarPair k X) i j n e

lemma res_cross (f : C(X,Y)) (e : i+j=n) (x : co k Y i) (y : co k Y j) :
    res f (cross e x y) = cross e (res f x) (res f y) :=
  pre_cup f (scalarPair k Y) e x y

lemma d_cross (e : i+j=n) (e' : i+1+j=n+1) (x : co k X i)
    {y : co k X j} (hy : d y = 0) :
    d (cross e x y) = cross e' (d x) y := by
  calc
    _ = cross e' (d x) y + (-1 : k)^i • cross (show i+(j+1)=n+1 by omega) x (d y) :=
        (data k X).leibniz (scalarPair k X) e x y
    _ = _ := by rw [hy,map_zero,smul_zero,add_zero]

lemma cl_cross (e : i+j=n) {x : co k X i} {y : co k X j}
    (hx : d x = 0) (hy : d y = 0) :
    cl (cross e x y) (by rw [d_cross e (by omega) x hy,hx,map_zero];rfl) =
      Fib.scalarProduct e (cl x hx) (cl y hy) := rfl

theorem connecting_product (h : Acyclic k U V) (e : i+j=n) (e' : i+1+j=n+1)
    (x : H k (U ∩ V : Set X) i) (y : H k X j) :
    connecting h n (Fib.scalarProduct e x (mapH k (inc (U ∩ V)) j y)) =
      Fib.scalarProduct e' (connecting h i x) y := by
  obtain ⟨z,t,hz,ht,he,hx,ht'⟩ := connects h x
  obtain ⟨v,hv,rfl⟩ := rep y
  rw [←ht',←hx,←cl_res,←cl_cross,←cl_cross]
  let z' : both k U V n :=
    (cross e z.1 (res (inc U) v),cross e z.2 (res (inc V) v))
  have diff : Δ z' = cross e (Δ z) (res (inc (U ∩ V)) v) := by
    change res (left U V) (cross e z.1 (res (inc U) v)) -
      res (right U V) (cross e z.2 (res (inc V) v)) = _
    rw [res_cross,res_cross,Δ_apply,map_sub]
    rfl
  have he' : dPair z' = ρ U V (cross e' t v) := by
    apply Prod.ext
    · change d (cross e z.1 (res (inc U) v)) = res (inc U) (cross e' t v)
      rw [d_cross e e' _ (by rw [←res_d,hv,map_zero]),res_cross,
        show d z.1 = res (inc U) t from congrArg Prod.fst he]
    · change d (cross e z.2 (res (inc V) v)) = res (inc V) (cross e' t v)
      rw [d_cross e e' _ (by rw [←res_d,hv,map_zero]),res_cross,
        show d z.2 = res (inc V) t from congrArg Prod.snd he]
  exact connecting_eq h ⟨z',cross e' t v,by rw [←Δ_d,he',Δ_ρ],
    by rw [d_cross e' (by omega) t hv,ht,map_zero];rfl,he',cl_congr diff,rfl⟩

theorem connecting_cup (h : Acyclic k U V)
    (x : H k (U ∩ V : Set X) 0) (y : H k X n) :
    connecting h n (Fib.scalarProduct (Nat.zero_add n) x (mapH k (inc (U ∩ V)) n y)) =
      Fib.scalarProduct (show 1+n=n+1 by omega) (connecting h 0 x) y :=
  connecting_product h (Nat.zero_add n) (by omega) x y

end MV
end Monodromy.Singular
