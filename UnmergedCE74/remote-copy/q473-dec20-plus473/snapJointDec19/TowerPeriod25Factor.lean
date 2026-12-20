import TowerPeriod25Cover

namespace Q473Plus.Cad

variable {U V X Y : Type} [Group U] [Group V]

/-- Construct the action on the base using any lift of a loop.
The kernel condition makes the choice of lift immaterial. -/
theorem period25_factor (π : U →* V) (onto : Function.Surjective π)
    (ρ : U →* Equiv.Perm X) (triv : ∀ u ∈ π.ker, ∀ x, ρ u x = x) :
    ∃! σ : V →* Equiv.Perm X, ∀ u, σ (π u) = ρ u := by
  classical
  have lifts := onto
  choose r hr using lifts
  have same (u w : U) (h : π u = π w) : ρ u = ρ w := by
    have hk : u⁻¹ * w ∈ π.ker := by
      change π (u⁻¹ * w) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    have ht : ρ (u⁻¹ * w) = 1 := Equiv.ext (triv _ hk)
    rw [map_mul, map_inv] at ht
    exact inv_mul_eq_one.mp ht
  let σ : V →* Equiv.Perm X := {
    toFun := fun v => ρ (r v)
    map_one' := (same (r 1) 1 ((hr 1).trans (map_one π).symm)).trans (map_one ρ)
    map_mul' := by
      intro a b
      change ρ (r (a * b)) = ρ (r a) * ρ (r b)
      rw [← map_mul]
      apply same
      rw [hr, map_mul, hr, hr] }
  have hs (u : U) : σ (π u) = ρ u := same _ _ (hr (π u))
  refine ⟨σ, hs, ?_⟩
  intro τ ht
  apply MonoidHom.ext
  intro v
  obtain ⟨u, rfl⟩ := onto v
  exact (ht u).trans (hs u).symm

/-- Any transition between levels is equivariant downstairs exactly
when it is equivariant upstairs, with the same underlying sheet sets. -/
theorem period25_factor_levels (π : U →* V) (onto : Function.Surjective π)
    (ρ : U →* Equiv.Perm X) (τ : U →* Equiv.Perm Y)
    (hx : ∀ u ∈ π.ker, ∀ x, ρ u x = x)
    (hy : ∀ u ∈ π.ker, ∀ y, τ u y = y) :
    ∃ (σ : V →* Equiv.Perm X) (δ : V →* Equiv.Perm Y),
      (∀ u, σ (π u) = ρ u) ∧ (∀ u, δ (π u) = τ u) ∧
      ∀ p : X → Y, (∀ v x, p (σ v x) = δ v (p x)) ↔
        (∀ u x, p (ρ u x) = τ u (p x)) := by
  obtain ⟨σ, hs, _⟩ := period25_factor π onto ρ hx
  obtain ⟨δ, hd, _⟩ := period25_factor π onto τ hy
  refine ⟨σ, δ, hs, hd, fun p => ⟨?_, ?_⟩⟩
  · intro h u x
    rw [← hs u, ← hd u]
    exact h (π u) x
  · intro h v x
    obtain ⟨u, rfl⟩ := onto v
    rw [hs, hd]
    exact h u x

end Q473Plus.Cad
