import Mathlib

namespace Q473

/-- Successive corrections in a possibly noncommutative group. -/
theorem closed_contains_of_layer_generation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (closed : IsClosed (U : Set G))
    (layer : ℕ → Set G)
    (small : ∀ V : Set G, IsOpen V → (1 : G) ∈ V → ∃ n, layer n ⊆ V)
    (generate : ∀ n, ∀ x ∈ layer n, ∃ u ∈ U, u⁻¹ * x ∈ layer (n + 1)) :
    layer 0 ⊆ (U : Set G) := by
  intro x hx
  have approx : ∀ n, ∃ u ∈ U, u⁻¹ * x ∈ layer n := by
    intro n
    induction n with
    | zero => exact ⟨1, U.one_mem, by simpa using hx⟩
    | succ n ih =>
      obtain ⟨u, hu, hr⟩ := ih
      obtain ⟨v, hv, hs⟩ := generate n _ hr
      exact ⟨u * v, U.mul_mem hu hv, by simpa [mul_assoc] using hs⟩
  by_contra h
  obtain ⟨n, hn⟩ := small ((fun y : G => x * y⁻¹) ⁻¹' (U : Set G)ᶜ)
    (closed.isOpen_compl.preimage (continuous_const.mul continuous_inv))
    (by simpa using h)
  obtain ⟨u, hu, hr⟩ := approx n
  have outside : x * (u⁻¹ * x)⁻¹ ∉ U := hn hr
  exact outside (by simpa [← mul_assoc] using hu)

end Q473
