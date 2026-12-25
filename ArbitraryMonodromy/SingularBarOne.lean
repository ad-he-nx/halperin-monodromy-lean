module

public import ArbitraryMonodromy.SingularBarFree

@[expose] public section

/-! No products have total degree one, so the first generator
space of a positive free algebra is exactly its degree-one piece. -/

noncomputable section
namespace Monodromy.PL.Bar

variable {V : ℕ → ModuleCat.{0} ℚ} {F M : DGA ℚ}

theorem Free.first_bijective (G : Free V F) (hu : F.unit ≠ 0) :
    Function.Bijective (G.generator 0) := by
  constructor
  · intro x y he
    exact G.cls_inj hu 0 (congrArg (F.decomposable 1).mkQ he)
  · intro x
    obtain ⟨v,z,hz,rfl⟩ := G.split x
    have he : F.decomposable 1 = ⊥ := F.no_products (n := 1) (by intros;omega) (by omega)
    rw [he,Submodule.mem_bot] at hz
    exact ⟨v,by rw [hz,add_zero]⟩

def Extension.first (E : Extension M) : M.Q 2 ≃ₗ[ℚ] E.F.obj 1 :=
  LinearEquiv.ofBijective (E.free.generator 0) (E.free.first_bijective E.unit_ne)

end Monodromy.PL.Bar
