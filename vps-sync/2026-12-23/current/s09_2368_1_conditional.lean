import Mathlib

namespace Q473.CE74

theorem s09_2368_1_conditional
    {G A K Γ : Type*} [AddCommGroup G] [AddCommGroup A] [Field K] [CharZero K]
    (e : G ≃+ A) (act : Γ → G ≃+ G) (aff : Γ → A ≃+ A)
    (σ : Γ → K ≃+* K) (point : K → K → A)
    (equivariance : ∀ g P, e (act g P) = aff g (e P))
    (coordinates : ∀ g x y, aff g (point x y) = point (σ g x) (σ g y))
    (rational : ∀ Q : A, Q + Q = 0 → Q ≠ 0 →
      ∃ x y : ℚ, Q = point (x : K) (y : K))
    (g : Γ) (P : G) (hP : P + P = 0) : act g P = P := by
  have ht : e P + e P = 0 := by
    rw [← map_add, hP, map_zero]
  apply e.injective
  rw [equivariance]
  by_cases hz : e P = 0
  · rw [hz, map_zero]
  · obtain ⟨x, y, hxy⟩ := rational (e P) ht hz
    rw [hxy, coordinates, map_ratCast, map_ratCast]

end Q473.CE74
