import Q473Plus.TateMatrix
import ITateModule

namespace Q473Plus.Lie.Grid.Model
open Matrix

variable {p g : ℕ} [Fact p.Prime] {T Γ : Type*}
  [AddCommGroup T] [Module ℤ_[p] T] [Group Γ]

/-- One integral basis, used for every element of the image and every level. -/
theorem tateBasisReduction05
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))
    (σ : Γ) (n : ℕ) (x : T) :
    (LinearMap.toMatrix B B (ρ σ).toLinearMap).map (PadicInt.toZModPow n) *ᵥ
      (fun i => PadicInt.toZModPow n (B.repr x i)) =
      (fun i => PadicInt.toZModPow n (B.repr (ρ σ x) i)) := by
  have e := LinearMap.toMatrix_mulVec_repr B B (ρ σ).toLinearMap x
  funext i
  have hi := congrArg (PadicInt.toZModPow n) (congrFun e i)
  change PadicInt.toZModPow n
    ((LinearMap.toMatrix B B (ρ σ).toLinearMap *ᵥ (fun j => B.repr x j)) i) =
    PadicInt.toZModPow n (B.repr (ρ σ x) i) at hi
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply] using hi

theorem tateBasisActionCongr05
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))
    (σ : Γ) (n : ℕ) {x y : T}
    (h : ∀ i, PadicInt.toZModPow n (B.repr x i) = PadicInt.toZModPow n (B.repr y i)) :
    ∀ i, PadicInt.toZModPow n (B.repr (ρ σ x) i) =
      PadicInt.toZModPow n (B.repr (ρ σ y) i) := by
  have e := tateBasisReduction05 B ρ σ n x
  rw [funext h, tateBasisReduction05 B ρ σ n y] at e
  exact fun i => congrFun e.symm i

end Q473Plus.Lie.Grid.Model
