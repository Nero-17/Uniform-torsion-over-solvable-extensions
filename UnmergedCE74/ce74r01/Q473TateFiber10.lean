import Q473Tate10

namespace Q473Plus.Cad

/-- Compare the fibre in the new basis with the original arithmetic image.
The comap identifies the ambient groups by conjugation. -/
theorem tate10FiberTransport
    {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (τ : tate10Fixing i →* G) (c : G)
    (comm : ∀ u : tate10Fixing i, τ u * c = c * ρ u.val)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d) :
    let transport := (MulAut.conj c).toMonoidHom.comp ρ.range.subtype
    τ.range = ((tate10Fixing i).map ρ.rangeRestrict).map transport ∧
    τ.range.comap transport = (tate10Fixing i).map ρ.rangeRestrict ∧
    (τ.range.comap transport).index ≠ 0 ∧
    (τ.range.comap transport).index ≤ d := by
  let transport := (MulAut.conj c).toMonoidHom.comp ρ.range.subtype
  have hinj : Function.Injective transport := by
    intro x y h
    exact Subtype.ext ((MulAut.conj c).injective h)
  have he (u : tate10Fixing i) :
      transport (ρ.rangeRestrict u.val) = τ u := by
    change c * ρ u.val * c⁻¹ = τ u
    rw [← comm u, mul_inv_cancel_right]
  have hr : τ.range = ((tate10Fixing i).map ρ.rangeRestrict).map transport := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u.val, u.property, rfl⟩, he u⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨⟨u, hu⟩, (he ⟨u, hu⟩).symm⟩
  have hc : τ.range.comap transport = (tate10Fixing i).map ρ.rangeRestrict := by
    rw [hr]
    ext x
    constructor
    · rintro ⟨y, hy, h⟩
      exact hinj h ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  refine ⟨hr, hc, ?_⟩
  rw [hc]
  exact tate10ActualImageIndex i ρ d hd

end Q473Plus.Cad
