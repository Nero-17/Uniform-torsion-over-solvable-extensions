import Mathlib

namespace Q473.CE74.Monodromy2638

/- For M the connected rational monodromy group, A = ℚ[M] and Γ the
monodromy in M. B is the coordinate ring after scalar extension.
The coefficient maps are projections along a rational basis of K.
The evaluation identity below is only needed at rational points. -/
theorem extendDensity {Γ A B K ι : Type*}
    [AddCommGroup A] [AddCommGroup B] [Field K] [CharZero K]
    (b : Module.Basis ι ℚ K)
    (ev : Γ → A →+ ℚ) (evK : Γ → B →+ K)
    (coeff : ι → B → A)
    (separate : ∀ f, (∀ i, coeff i f = 0) → f = 0)
    (compat : ∀ γ i f, ev γ (coeff i f) = b.repr (evK γ f) i)
    (dense : ∀ f, (∀ γ, ev γ f = 0) → f = 0) :
    ∀ f, (∀ γ, evK γ f = 0) → f = 0 := by
  intro f hf
  apply separate f
  intro i
  apply dense
  intro γ
  rw [compat, hf γ, map_zero]
  rfl

/- The coefficient of Ad(g)y modulo Lie Δ is a regular function on M.
Differentiating it at the identity gives the coefficient of [x,y].
Only its values at monodromy points are required for invariance. -/
theorem compactLieIdeal {Γ B K L : Type*}
    [Field K] [AddCommGroup B] [LieRing L] [LieAlgebra K L]
    (D : Submodule K L) (evK : Γ → B →+ K)
    (dense : ∀ f, (∀ γ, evK γ f = 0) → f = 0)
    (adΓ : Γ → L → L)
    (stable : ∀ γ y, y ∈ D → adΓ γ y ∈ D)
    (tests : Set (L →ₗ[K] K))
    (detect : ∀ z, z ∈ D ↔ ∀ t ∈ tests, t z = 0)
    (matrixCoeff : L → (L →ₗ[K] K) → B)
    (evalAd : ∀ γ y t, evK γ (matrixCoeff y t) = t (adΓ γ y))
    (tangent : L → B →+ K)
    (diffAd : ∀ x y t, tangent x (matrixCoeff y t) = t ⁅x, y⁆) :
    ∀ x y : L, y ∈ D → ⁅x, y⁆ ∈ D := by
  intro x y hy
  apply (detect _).mpr
  intro t ht
  have hz : matrixCoeff y t = 0 := by
    apply dense
    intro γ
    rw [evalAd]
    exact (detect _).mp (stable γ y hy) t ht
  rw [← diffAd, hz, map_zero]

end Q473.CE74.Monodromy2638

#print axioms Q473.CE74.Monodromy2638.extendDensity
#print axioms Q473.CE74.Monodromy2638.compactLieIdeal
