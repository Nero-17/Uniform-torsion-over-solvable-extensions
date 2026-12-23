import Mathlib

namespace Q473.CE74.Vertical2741

/-- In flat coordinates along a smooth fibre path, v is the velocity,
D is the base differential and P the period differential. Every linear
section of the base differential gives an injective transverse map. -/
theorem fibre_constant_transverse
    {E B F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : ℝ → E →ₗ[ℝ] B) (P : ℝ → E →ₗ[ℝ] F)
    (same : ∀ t, LinearMap.ker (D t) = LinearMap.ker (P t))
    (v : ℝ → E) (vertical : ∀ t, D t (v t) = 0)
    (period : ℝ → F) (chain : ∀ t, HasDerivAt period (P t (v t)) t) :
    (∀ x y, period x = period y) ∧
    (∀ t (s : B →ₗ[ℝ] E), Function.RightInverse s (D t) →
      Function.Injective ((P t).comp s)) := by
  constructor
  · have zero : ∀ t, deriv period t = 0 := by
      intro t
      rw [(chain t).deriv, ← LinearMap.mem_ker, ← same t]
      exact vertical t
    exact is_const_of_deriv_eq_zero (fun t => (chain t).differentiableAt) zero
  · intro t s hs a b h
    have hz : s a - s b ∈ LinearMap.ker (P t) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact h
    rw [← same t, LinearMap.mem_ker, map_sub, hs a, hs b, sub_eq_zero] at hz
    exact hz

end Q473.CE74.Vertical2741
#print axioms Q473.CE74.Vertical2741.fibre_constant_transverse
