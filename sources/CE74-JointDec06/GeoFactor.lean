import TowerPeriod25Factor

namespace Q473Plus.Cad

/-- Descending both actions preserves the given transition map. -/
theorem geo_factor_transition {U V X Y : Type} [Group U] [Group V]
    (π : U →* V) (onto : Function.Surjective π)
    (ρ : U →* Equiv.Perm X) (τ : U →* Equiv.Perm Y)
    (hx : ∀ u ∈ π.ker, ∀ x, ρ u x = x)
    (hy : ∀ u ∈ π.ker, ∀ y, τ u y = y)
    (p : X → Y) (hp : ∀ u x, p (ρ u x) = τ u (p x)) :
    ∃ (σ : V →* Equiv.Perm X) (δ : V →* Equiv.Perm Y),
      (∀ u, σ (π u) = ρ u) ∧ (∀ u, δ (π u) = τ u) ∧
      ∀ v x, p (σ v x) = δ v (p x) := by
  obtain ⟨σ, δ, hs, hd, equivariant⟩ := period25_factor_levels π onto ρ τ hx hy
  exact ⟨σ, δ, hs, hd, (equivariant p).mpr hp⟩

end Q473Plus.Cad
