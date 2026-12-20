import TowerPeriod25Factor

namespace Q473Plus.Cad

theorem geoFiber_descent {U V L : Type} [Group U] [Group V]
    (π : U →* V) (onto : Function.Surjective π)
    (ρ : U →* Equiv.Perm L) (ad : L → L → L)
    (centerless : Function.Injective ad)
    (conjugate : ∀ u x y, ad (ρ u x) y = ρ u (ad x ((ρ u).symm y)))
    (commute : ∀ u ∈ π.ker, ∀ x y, ρ u (ad x y) = ad x (ρ u y)) :
    (∀ u ∈ π.ker, ∀ x, ρ u x = x) ∧
    ∃ σ : V →* Equiv.Perm L, ∀ u, σ (π u) = ρ u := by
  have trivialFiber : ∀ u ∈ π.ker, ∀ x, ρ u x = x := by
    intro u hu x
    apply centerless
    funext y
    rw [conjugate, commute u hu, Equiv.apply_symm_apply]
  obtain ⟨σ, _, hσ, _⟩ :=
    period25_factor_levels π onto ρ ρ trivialFiber trivialFiber
  exact ⟨trivialFiber, σ, hσ⟩

end Q473Plus.Cad
