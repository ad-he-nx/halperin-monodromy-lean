module

public import ArbitraryMonodromy.SingularData
public import ArbitraryMonodromy.CoboundaryProduct
public import ArbitraryMonodromy.Descend

@[expose] public section

/-! The Serre filtration of a singular simplex uses the dimension of
its projection after degeneracies are removed. A witness of an upper
bound is a factorization through a smaller ordinal, allowing any
monotone map. The two faces of an Alexander–Whitney term have bounds
whose sum is the original bound. -/

noncomputable section
namespace Monodromy.Singular
open LocalSystems CategoryTheory
universe u v w
variable {k : Type u} [Field k] {X : Type v} [TopologicalSpace X]
    {Y : Type w} [TopologicalSpace Y] {n a b t m : ℕ}


def cohomology (k : Type u) [Field k] (X : Type v) [TopologicalSpace X] :
    Cohomology.{u,v,max u v} k X := (data k X).cochains.cohomology

def Factors (σ : Simplex X n) (m : ℕ) : Prop :=
  ∃ (τ : Simplex X m) (θ : Fin (n+1) →o Fin (m+1)), σ = τ.comp (onDelta θ)

lemma Factors.self (σ : Simplex X n) : Factors σ n :=
  ⟨σ,OrderHom.id,by rw [onDelta_id]; rfl⟩

lemma Factors.face {σ : Simplex X n} (h : Factors σ m) (f : Fin (a+1) →o Fin (n+1)) :
    Factors (σ.comp (onDelta f)) m := by
  obtain ⟨τ,θ,rfl⟩ := h
  exact ⟨τ,θ.comp f,by rw [onDelta_comp]; rfl⟩

open SimplexData in
lemma split_ordinal (e : a+b=t) (θ : Fin (t+1) →o Fin (m+1)) :
    ∃ (r s : ℕ), r+s=m ∧
      (∃ (f : Fin (a+1) →o Fin (r+1)) (i : Fin (r+1) →o Fin (m+1)),
        θ.comp (front e) = i.comp f) ∧
      (∃ (g : Fin (b+1) →o Fin (s+1)) (j : Fin (s+1) →o Fin (m+1)),
        θ.comp (back e) = j.comp g) := by
  let c : Fin (t+1) := ⟨a,by omega⟩
  let r := (θ c).val
  have hr : r ≤ m := Nat.le_of_lt_succ (θ c).isLt
  have left (i) : (θ (front e i)).val ≤ r := θ.monotone (show front e i ≤ c from
    Nat.le_of_lt_succ i.isLt)
  have right (j) : r ≤ (θ (back e j)).val := θ.monotone (show c ≤ back e j from
    Nat.le_add_right a j.val)
  refine ⟨r,m-r,by omega,?_,?_⟩
  · let f : Fin (a+1) →o Fin (r+1) :=
      ⟨fun i => ⟨(θ (front e i)).val,Nat.lt_succ_of_le (left i)⟩,
       fun _ _ h => θ.monotone ((front e).monotone h)⟩
    exact ⟨f,⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => h⟩,by ext; rfl⟩
  · let g : Fin (b+1) →o Fin (m-r+1) :=
      ⟨fun j => ⟨(θ (back e j)).val-r,by have := (θ (back e j)).isLt; omega⟩,
       fun _ _ h => Nat.sub_le_sub_right (θ.monotone ((back e).monotone h)) r⟩
    refine ⟨g,⟨fun j => ⟨j.val+r,by omega⟩,fun _ _ h => Nat.add_le_add_right h r⟩,?_⟩
    ext j
    exact (Nat.sub_add_cancel (right j)).symm

lemma Factors.split {σ : Simplex X t} (h : Factors σ m) (e : a+b=t) :
    ∃ r s, r+s=m ∧ Factors (σ.comp (onDelta (SimplexData.front e))) r ∧
      Factors (σ.comp (onDelta (SimplexData.back e))) s := by
  obtain ⟨τ,θ,rfl⟩ := h
  obtain ⟨r,s,eq,⟨f,i,hi⟩,⟨g,j,hj⟩⟩ := split_ordinal e θ
  refine ⟨r,s,eq,⟨τ.comp (onDelta i),f,?_⟩,⟨τ.comp (onDelta j),g,?_⟩⟩
  · have H := congrArg onDelta hi
    rw [onDelta_comp,onDelta_comp] at H
    exact congrArg τ.comp H
  · have H := congrArg onDelta hj
    rw [onDelta_comp,onDelta_comp] at H
    exact congrArg τ.comp H

end Monodromy.Singular
