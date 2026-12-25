module

public import ArbitraryMonodromy.SingularGeneratorPartial

@[expose] public section

/-! Projection to any subset of the generators. If the discarded
generators have the least degrees, the kernel of the projection is a
differential ideal. -/

noncomputable section
namespace Monodromy.PL.DGA.Presentation
variable {k : Type} [Field k] {A : DGA k} {ι : Type} {t : ι → ℕ} {n i j l : ℕ}
variable (P : A.Presentation t) {S T : Set ι} {a : ι}

open Classical in
def r (S : Set ι) : A.GradedHom A :=
  (P.lift A (fun b => if b ∈ S then P.x b else 0)).choose

lemma keep (ha : a ∈ S) : (P.r S).map (t a) (P.x a) = P.x a := by
  classical
  exact ((P.lift A (fun b => if b ∈ S then P.x b else 0)).choose_spec a).trans
    (ite_eq_left ha)

lemma discard (ha : a ∉ S) : (P.r S).map (t a) (P.x a) = 0 := by
  classical
  exact ((P.lift A (fun b => if b ∈ S then P.x b else 0)).choose_spec a).trans
    (ite_eq_right ha)

lemma r_small (h : T ⊆ S) (x : A.obj i) :
    (P.r T).map i ((P.r S).map i x) = (P.r T).map i x := by
  apply P.ext ((P.r T).comp (P.r S)) (P.r T) _ i x
  intro b
  change (P.r T).map _ ((P.r S).map _ (P.x b)) = _
  by_cases hb : b ∈ S
  · rw [P.keep hb]
  rw [P.discard hb,map_zero,P.discard (fun h' => hb (h h'))]

lemma r_large (h : T ⊆ S) (x : A.obj i) :
    (P.r S).map i ((P.r T).map i x) = (P.r T).map i x := by
  apply P.ext ((P.r S).comp (P.r T)) (P.r T) _ i x
  intro b
  change (P.r S).map _ ((P.r T).map _ (P.x b)) = _
  by_cases hb : b ∈ T
  · rw [P.keep hb,P.keep (h hb)]
  rw [P.discard hb,map_zero]

lemma idem (S : Set ι) (x : A.obj i) :
    (P.r S).map i ((P.r S).map i x) = (P.r S).map i x := P.r_large (Set.Subset.refl S) x

lemma r_all (x : A.obj i) : (P.r Set.univ).map i x = x :=
  P.ext (P.r Set.univ) (GradedHom.id A) (fun _ => P.keep (Set.mem_univ _)) i x

def After (t : ι → ℕ) (S : Set ι) : Prop := ∀ a ∉ S, ∀ b ∈ S, t a ≤ t b

lemma below (h : ∀ b ∈ S, i < t b) (hi : 0 < i) (x : A.obj i) :
    (P.r S).map i x = 0 := by
  induction i,x using P.induction with
  | unit => omega
  | gen b => exact P.discard (fun hb => (lt_irrefl _ (h b hb)))
  | zero i => rw [map_zero]
  | add i x y hx hy => rw [map_add,hx h hi,hy h hi,add_zero]
  | smul i c x hx => rw [map_smul,hx h hi,smul_zero]
  | mul i j n e x y hx hy =>
    rw [GradedHom.map_mul]
    by_cases h' : 0 < i
    · rw [hx (fun b hb => by have := h b hb; omega) h',LinearMap.map_zero₂]
    rw [hy (fun b hb => by have := h b hb; omega) (by omega),map_zero]

lemma closed (hm : A.MinimalDifferential) (ha : ∀ b ∈ S, t a ≤ t b) :
    (P.r S).map (t a+1) (A.d (t a) (P.x a)) = 0 := by
  suffices A.decomposable (t a+1) ≤ LinearMap.ker ((P.r S).map (t a+1)) from
    this (hm.decomposes _ (by have := P.positive a; omega) _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,e,hi,hj,x,y,rfl⟩
  change (P.r S).map _ (A.mul i j _ e x y) = 0
  rw [GradedHom.map_mul]
  by_cases h : i = 1
  · subst i
    rw [hm.degree_one.elim x 0,map_zero,LinearMap.map_zero₂]
  rw [P.below (fun b hb => by have := ha b hb; omega) hj y,map_zero]

lemma stable (hm : A.MinimalDifferential) (hs : After t S) (x : A.obj i) :
    (P.r S).map (i+1) (A.d i ((P.r S).map i x)) = (P.r S).map (i+1) (A.d i x) := by
  induction i,x using P.induction with
  | unit => rw [GradedHom.map_unit]
  | gen b =>
    by_cases hb : b ∈ S
    · rw [P.keep hb]
    rw [P.discard hb,map_zero,map_zero,P.closed hm (hs b hb)]
  | zero i => rw [map_zero]
  | add i x y hx hy => simp only [map_add,hx,hy]
  | smul i c x hx => simp only [map_smul,hx]
  | mul i j n e x y hx hy =>
    subst n
    rw [GradedHom.map_mul,A.leibniz,A.leibniz,map_add,map_add,map_smul,map_smul,
      GradedHom.map_mul,GradedHom.map_mul,GradedHom.map_mul,GradedHom.map_mul,hx,hy,idem,idem]

def part (S : Set ι) (i : ℕ) := LinearMap.range ((P.r S).map i)

lemma mem {x : A.obj i} : x ∈ P.part S i ↔ (P.r S).map i x = x :=
  ⟨fun ⟨_,e⟩ => e ▸ P.idem S _,fun h => ⟨_,h⟩⟩

lemma part_mono (h : T ⊆ S) (i : ℕ) : P.part T i ≤ P.part S i := by
  rintro _ ⟨x,rfl⟩
  exact P.mem.mpr (P.r_large h x)

lemma mul_mem (e : i+j=l) {x : A.obj i} {y : A.obj j}
    (hx : x ∈ P.part S i) (hy : y ∈ P.part S j) :
    A.mul i j l e x y ∈ P.part S l := by
  rw [P.mem,GradedHom.map_mul,P.mem.mp hx,P.mem.mp hy]

end Monodromy.PL.DGA.Presentation
