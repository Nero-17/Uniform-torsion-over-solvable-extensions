import X01

namespace Q473.Audit.Y01

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] (b : Module.Basis ι ℝ V)

theorem integral_span_data :
    DiscreteTopology (Submodule.span ℤ (Set.range b)) ∧
    Module.Finite ℤ (Submodule.span ℤ (Set.range b)) ∧
    Submodule.span ℝ ((Submodule.span ℤ (Set.range b) : Submodule ℤ V) : Set V) = ⊤ := by
  classical
  refine ⟨inferInstance, Module.Finite.of_basis (b.restrictScalars ℤ), ?_⟩
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_mono (Submodule.subset_span (R := ℤ))

theorem finite_order_from_period_basis {G : Type*} [Group G]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (norm_sq : ∀ x : V, ‖x‖ ^ 2 = W07.riemannMetric E J x x)
    (ρ : G →* (Submodule.span ℤ (Set.range b) ≃ₗ[ℤ] Submodule.span ℤ (Set.range b)))
    (faithful : Function.Injective ρ) (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Submodule.span ℤ (Set.range b)), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Submodule.span ℤ (Set.range b)), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y)) :
    Finite G ∧ ∀ g : G, IsOfFinOrder g ∧ IsOfFinOrder (ρ g) := by
  classical
  obtain ⟨hd, _, hs⟩ := integral_span_data b
  letI := hd
  exact X01.finite_order_of_polar_action (Submodule.span ℤ (Set.range b))
    (b.restrictScalars ℤ) hs E J norm_sq ρ faithful F lift polar holomorphic

end Q473.Audit.Y01
