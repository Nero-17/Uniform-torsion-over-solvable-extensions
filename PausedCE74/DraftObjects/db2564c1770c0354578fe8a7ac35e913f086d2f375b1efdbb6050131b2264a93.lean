import NearbyUpper24
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.Limit Q473.Rank
variable {p d r n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]
noncomputable def nearbyBlocks12 (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (c : Fin r → Fin r → σ → ℤ_[p]) (j l : Fin r) : Mat d p :=
  fun i k => ∑ s, c j l s * (A s i k : ℤ_[p])

theorem nearby_integral_act12 (A : σ → Matrix (Fin d) (Fin d) ℤ)
    (c : Fin r → Fin r → σ → ℤ_[p]) (x : Fin r × Fin d → ℤ_[p]) :
    Function.curry (integralBlockAction A (RingHom.id ℤ_[p]) c x) =
      act (nearbyBlocks12 A c) (Function.curry x) := by
  funext j i
  simp [Function.curry, integralBlockAction, act, nearbyBlocks12,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  all_goals
    apply Finset.sum_congr rfl
    intro l _
    exact Finset.sum_comm

theorem nearby_upper_columns34 {V : Type} [CommRing V]
    (j : ℤ_[p] →+* V) (β : Fin r → V) (w : Fin d → V)
    (A : σ → Matrix (Fin d) (Fin d) ℤ) (c : Fin r → Fin r → σ → ℤ_[p])
    (upper : ∀ y, along j β ((p : V)^n) w
      (Function.curry (integralBlockAction A (RingHom.id ℤ_[p]) c y))) :
    let F := columnBlock j β (nearbyBlocks12 A c)
    (∀ z i, flat j β (act (nearbyBlocks12 A c) z) i = ∑ l, ∑ k, F l i k * j (z l k)) ∧
    (∀ l, ∃ u : Fin d → V, ∀ i k, (p : V)^n ∣ F l i k - w i * u k) := by
  intro F
  have h (z : Fin r → Fin d → ℤ_[p]) : along j β ((p : V)^n) w (act (nearbyBlocks12 A c) z) := by
    have hu := upper (Function.uncurry z)
    rw [nearby_integral_act12] at hu
    exact hu
  exact ⟨fun z i => flat_act j β (nearbyBlocks12 A c) z i,
    fun l => along_columns j β ((p : V)^n) w (nearbyBlocks12 A c) h l⟩
#print axioms nearby_upper_columns34
end Q473Plus.Lie.Nearby
