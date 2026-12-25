module

public import ArbitraryMonodromy.PureHomotopy
public import ArbitraryMonodromy.PureBetti

@[expose] public section

/-! Koszul vanishing from a regular sequence contained in the equation ideal. -/

noncomputable section
namespace Monodromy.Pure
open MvPolynomial Module CategoryTheory
universe u v
variable {ι : Type v} {k : Type u} [Field k]
local notation "S" => MvPolynomial ι k
local notation "Seq" => List (MvPolynomial ι k × ℤ)
variable {F : List (MvPolynomial ι k × ℤ)} {i n : ℤ} {w : ι → ℤ}

variable {J : Ideal (MvPolynomial ι k)} {g : MvPolynomial ι k}

theorem generator {f : S × ℤ} (h : f ∈ F) : Nonempty (Homotopy F f.1) := by
  induction F with
  | nil => simp at h
  | cons a F ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨Homotopy.head _ _⟩
    · obtain ⟨H⟩ := ih hs
      exact ⟨H.tail _⟩

theorem null_homotopic (h : g ∈ Ideal.ofList (F.map Prod.fst)) :
    Nonempty (Homotopy F g) := by
  unfold Ideal.ofList at h
  induction h using Submodule.span_induction with
  | mem g h =>
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact generator hf
  | zero => exact ⟨Homotopy.zero F⟩
  | add _ _ _ _ hx hy => exact ⟨(Classical.choice hx).add (Classical.choice hy)⟩
  | smul a _ _ hx => exact ⟨(Classical.choice hx).mul a⟩

/-- If g acts null-homotopically and is regular modulo J, exactness
one degree higher modulo (J,g) gives exactness in the original degree. -/
theorem peel (reg : RegularMod J g) (H : Homotopy F g)
    (ih : ∀ y ∈ layer F (i+1), d F y ∈ modSpace (cut J g) F →
      ∃ z, y - d F z ∈ modSpace (cut J g) F)
    (x : space F) (hx : x ∈ layer F i) (hd : d F x ∈ modSpace J F) :
    ∃ z, x - d F z ∈ modSpace J F := by
  have hc : d F (H.op x) ∈ modSpace (cut J g) F := by
    refine (mod_cut _).mpr ⟨x,?_⟩
    rw [← H.equation,sub_add_cancel_left]
    exact Submodule.neg_mem _ (H.reduce hd)
  obtain ⟨v,hv⟩ := ih (H.op x) (H.raise hx) hc
  obtain ⟨z,hz⟩ := (mod_cut _).mp hv
  refine ⟨z,mod_cancel reg ?_⟩
  have dmem := mod_d hz
  rw [map_sub,map_sub,square,sub_zero,d_scale] at dmem
  rw [map_sub,← H.equation,add_sub_right_comm]
  exact Submodule.add_mem _ dmem (H.reduce hd)

/-- A regular sequence in the equation ideal bounds the degree of Koszul homology. -/
theorem depth {gs : List S} (reg : RegularTail J gs)
    (mem : ∀ g ∈ gs, g ∈ Ideal.ofList (F.map Prod.fst))
    (above : (F.length : ℤ) < i + gs.length)
    (x : space F) (hx : x ∈ layer F i) (hd : d F x ∈ modSpace J F) :
    ∃ z, x - d F z ∈ modSpace J F := by
  induction gs generalizing i J x with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,add_zero] at above
    rw [layer_top above] at hx
    refine ⟨0,?_⟩
    rw [map_zero,show x = 0 from hx,sub_zero]
    exact Submodule.zero_mem _
  | cons g gs ih =>
    obtain ⟨H⟩ := null_homotopic (mem g (by simp))
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at above
    exact peel reg.1 H (ih reg.2 (fun a ha => mem a (by simp [ha])) (by omega)) x hx hd

theorem acyclic {gs : List S} (reg : RegularTail ⊥ gs)
    (mem : ∀ g ∈ gs, g ∈ Ideal.ofList (F.map Prod.fst))
    (above : (F.length : ℤ) < i + gs.length) (hf : Homogeneous w F) :
    cycles w F i n = boundaries w F i n := by
  apply le_antisymm _ (boundaries_le hf)
  rintro x ⟨hx,hd⟩
  have h : d F x ∈ modSpace ⊥ F := by rw [mod_bot]; exact hd
  obtain ⟨z,hz⟩ := depth reg mem above x (part_le hx) h
  rw [mod_bot,Submodule.mem_bot,sub_eq_zero] at hz
  refine ⟨project w F (i+1) n z,projected _,?_⟩
  rw [← project_d hf,add_sub_cancel_right,← hz,project_of_mem hx]


end Monodromy.Pure
