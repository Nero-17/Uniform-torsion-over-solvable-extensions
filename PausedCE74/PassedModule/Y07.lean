import X01

namespace Q473.Audit.Y07
open W07
universe u

@[instance_reducible] noncomputable def metricCore {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (symm : ∀ x y, riemannMetric E J x y = riemannMetric E J y x)
    (pos : ∀ x : V, x ≠ 0 → 0 < riemannMetric E J x x) :
    InnerProductSpace.Core ℝ V where
  inner x y := riemannMetric E J x y
  conj_inner_symm x y := by simp [symm x y]
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · simp [hx]
    · simpa using (pos x hx).le
  definite x hx := by
    by_contra hn
    exact (pos x hn).ne' hx
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y c := by simp

private abbrev normTopology (V : Type u) [NormedAddCommGroup V] : TopologicalSpace V :=
  inferInstance

theorem finite_polar {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    {ι G : Type*} [Finite ι] [Group G] (b : Module.Basis ι ℤ Λ)
    (spans : Submodule.span ℝ (Λ : Set V) = ⊤)
    (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V)
    (alt : ∀ x, E x x = 0) (complex : ∀ x, J (J x) = -x)
    (compatible : ∀ x y, E (J x) (J y) = E x y)
    (positive : ∀ x : V, x ≠ 0 → 0 < E x (J x))
    (ρ : G →* (Λ ≃ₗ[ℤ] Λ)) (faithful : Function.Injective ρ)
    (F : G → V →ₗ[ℝ] V)
    (lift : ∀ g (x : Λ), (ρ g x : V) = F g x)
    (polar : ∀ g (x y : Λ), E (ρ g x) (ρ g y) = E x y)
    (holomorphic : ∀ g y, F g (J y) = J (F g y)) :
    Finite G ∧ ∀ g : G, IsOfFinOrder g ∧ IsOfFinOrder (ρ g) := by
  obtain ⟨hs, hp⟩ := symmetric_positive E J alt complex compatible positive
  let originalNorm : NormedAddCommGroup V := inferInstance
  have discrete : @DiscreteTopology Λ (TopologicalSpace.induced
      (fun x : Λ => (x : V)) (@normTopology V originalNorm)) := inferInstance
  have cont : ∀ (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U]
      [FiniteDimensional ℝ U] (f : U →ₗ[ℝ] V), Continuous f := by
    intro U _ _ _ f
    exact f.continuous_of_finiteDimensional
  let originalModule : Module ℝ V := inferInstance
  have originalFinite : FiniteDimensional ℝ V := inferInstance
  letI core : InnerProductSpace.Core ℝ V := metricCore E J hs hp
  let pre : PreInnerProductSpace.Core ℝ V := inferInstance
  letI newNorm : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _ core
  letI : Module ℝ V := originalModule
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore pre
  letI : FiniteDimensional ℝ V := originalFinite
  have hle : @normTopology V newNorm ≤ @normTopology V originalNorm :=
    continuous_id_iff_le.mp (cont V (LinearMap.id : V →ₗ[ℝ] V))
  have newDiscrete : @DiscreteTopology Λ (TopologicalSpace.induced
      (fun x : Λ => (x : V)) (@normTopology V newNorm)) := by
    constructor
    apply le_bot_iff.mp
    refine le_trans ?_ discrete.eq_bot.le
    intro s hs
    obtain ⟨U, hU, e⟩ := hs
    refine ⟨U, ?_, e⟩
    apply hle
    exact hU
  have hn (x : V) : ‖x‖ ^ 2 = riemannMetric E J x x := by
    rw [← real_inner_self_eq_norm_sq]
    rfl
  exact @X01.finite_order_of_polar_action V newNorm _ originalFinite Λ newDiscrete
    ι G _ _ b spans E J hn ρ faithful F lift polar holomorphic

end Q473.Audit.Y07
