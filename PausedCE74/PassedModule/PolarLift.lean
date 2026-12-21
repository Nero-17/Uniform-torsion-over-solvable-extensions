import X01

namespace Q473.Audit.PolarLift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]

theorem finite_of_exponential_action {ι G W : Type*} [Finite ι] [Group G]
    (b : Module.Basis ι ℤ Λ)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (norm_sq : ∀ x : V, ‖x‖ ^ 2 = W07.riemannMetric E J x x)
    (ρ : G →* (Λ ≃ₗ[ℤ] Λ))
    (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Λ), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Λ), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y))
    (action : G → W → W) (separate : Function.Injective action)
    (exp : V → W) (onto : Function.Surjective exp)
    (natural : ∀ g x, action g (exp x) = exp (F g x)) :
    Function.Injective ρ ∧ Finite G ∧ ∀ g : G, IsOfFinOrder g ∧ IsOfFinOrder (ρ g) := by
  have faithful : Function.Injective ρ := by
    intro g h eq
    have same : ∀ x : V, F g x = F h x := by
      intro x
      have hx : x ∈ Submodule.span ℝ (Λ : Set V) := by
        rw [spans]
        exact Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy => exact (lift g ⟨y, hy⟩).symm.trans (by rw [eq]; exact lift h ⟨y, hy⟩)
      | zero => rw [map_zero, map_zero]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, map_smul, hx]
    apply separate
    funext x
    obtain ⟨y, rfl⟩ := onto x
    rw [natural, natural, same]
  exact ⟨faithful, X01.finite_order_of_polar_action Λ b spans E J norm_sq ρ faithful F lift
    polar holomorphic⟩

end Q473.Audit.PolarLift
