module

public import ArbitraryMonodromy.SingularOcticInvariant
public import ArbitraryMonodromy.FilteredTorusNeg

@[expose] public section

/-! The involution inside the cyclic group kills all odd-degree
cohomology in the quotient. The remaining support is in 0, 2 and 4. -/

noncomputable section
namespace Monodromy.Singular.Octic

lemma neg_inv {n : ℕ} (x : H ℚ X n) :
    mapH ℚ (Torus.neg 4) n (mapH ℚ q n x) = mapH ℚ q n x := by
  have he : q.comp (Torus.neg 4) = q :=
    ContinuousMap.ext fun t => (q_eq.mpr ⟨4,by decide,rot_four t⟩).symm
  unfold mapH
  rw [← LinearMap.comp_apply,← induce_comp,he]

lemma vanish_odd {n : ℕ} (hn : Odd n) (x : H ℚ X n) : x = 0 := by
  have he := neg_inv x
  rw [Torus.neg_action,hn.neg_one_pow,neg_smul,one_smul] at he
  apply inj
  rw [map_zero]
  have h : (2:ℚ) • mapH ℚ q n x = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp he
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem vanish (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) (h4 : n ≠ 4) :
    Subsingleton (H ℚ X n) := by
  rcases lt_or_ge 4 n with hn|hn
  · have := Torus.higher ℚ 4 n hn
    exact (inj n).subsingleton
  · have ho : Odd n := by
      have : n = 1 ∨ n = 3 := by omega
      rcases this with rfl|rfl <;> decide
    exact ⟨fun x y => (vanish_odd ho x).trans (vanish_odd ho y).symm⟩

end Monodromy.Singular.Octic
