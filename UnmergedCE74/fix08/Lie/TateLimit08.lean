import TateAction06

namespace Q473Plus.Lie.Grid.Model
open Matrix

variable {p g : ℕ} [Fact p.Prime] {T Γ : Type*}
    [AddCommGroup T] [Module ℤ_[p] T] [Group Γ]
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))

theorem tateLimitAction08 (s t : Γ) (x : T) {n m : ℕ} (h : n ≤ m)
    (i : Fin (2*g)) :
    let A := fun (k : ℕ) (u : Γ) =>
      (LinearMap.toMatrix B B (ρ u).toLinearMap).map (PadicInt.toZModPow k)
    let v := fun (k : ℕ) => fun j => PadicInt.toZModPow k (B.repr x j)
    (((A m s *ᵥ (A m t *ᵥ v m)) i).val : ZMod (p^n)) =
      (A n (s*t) *ᵥ v n) i := by
  dsimp only
  rw [tateBasisReduction05 B ρ t m x, tateBasisReduction05 B ρ s m (ρ t x),
    tateBasisReduction05 B ρ (s*t) n x, map_mul]
  exact Q473.ITateProd.reduce_val h (B.repr (ρ s (ρ t x)) i)

end Q473Plus.Lie.Grid.Model
