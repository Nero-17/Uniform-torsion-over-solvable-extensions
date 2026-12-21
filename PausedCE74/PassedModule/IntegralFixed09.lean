import TateBasis05

namespace Q473Plus.Lie.Grid.Model
open Matrix

theorem tate_integral_fixed_zero09 {p g : ℕ} [Fact p.Prime]
    {T Γ L : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Field L]
    (B : Module.Basis (Fin (2*g)) ℤ_[p] T) (ρ : Γ →* (T ≃ₗ[ℤ_[p]] T))
    (S : Subgroup Γ) (j : ℤ_[p] →+* L) (hj : Function.Injective j)
    (noFixed : ∀ v : Fin (2*g) → L,
      (∀ a : S, (LinearMap.toMatrix B B (ρ a.val).toLinearMap).map j *ᵥ v = v) → v = 0)
    (x : T) (hx : ∀ a : S, ρ a.val x = x) : x = 0 := by
  have hz := noFixed (fun i => j (B.repr x i)) (by
    intro a
    funext i
    have h := congrArg j (congrFun
      (LinearMap.toMatrix_mulVec_repr B B (ρ a.val).toLinearMap x) i)
    change j ((LinearMap.toMatrix B B (ρ a.val).toLinearMap *ᵥ
      (fun k => B.repr x k)) i) = j (B.repr (ρ a.val x) i) at h
    rw [hx a] at h
    simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply] using h)
  apply B.repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  change B.repr x i = 0
  apply hj
  rw [map_zero]
  exact congrFun hz i

end Q473Plus.Lie.Grid.Model
