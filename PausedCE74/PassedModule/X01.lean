import W01
import W07

namespace Q473.Audit.X01

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]

theorem finite_order_of_polar_action {ι G : Type*} [Finite ι] [Group G]
    (b : Module.Basis ι ℤ Λ)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (norm_sq : ∀ x : V, ‖x‖ ^ 2 = W07.riemannMetric E J x x)
    (ρ : G →* (Λ ≃ₗ[ℤ] Λ)) (faithful : Function.Injective ρ)
    (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Λ), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Λ), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y)) :
    Finite G ∧ ∀ g : G, IsOfFinOrder g ∧ IsOfFinOrder (ρ g) := by
  have metric (g : G) (x : Λ) : ‖(ρ g x : V)‖ = ‖(x : V)‖ := by
    have eq := W07.lattice_metric Λ.toAddSubgroup spans E J (F g)
      (ρ g).toAddEquiv (lift g) (polar g) (holomorphic g) x x
    have hs : ‖(ρ g x : V)‖ ^ 2 = ‖(x : V)‖ ^ 2 := by
      rw [norm_sq, norm_sq]
      exact eq
    nlinarith [norm_nonneg (ρ g x : V), norm_nonneg (x : V)]
  letI : Finite G := W01.finite_faithful_isometries Λ b ρ faithful metric
  refine ⟨inferInstance, fun g => ?_⟩
  have hg : IsOfFinOrder g := isOfFinOrder_of_finite g
  refine ⟨hg, ?_⟩
  obtain ⟨n, hn, heq⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow, heq, map_one]

end Q473.Audit.X01
