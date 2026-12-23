import Mathlib

namespace Q473.Closed2194

/-- The same basis exponentials supply corrections at every depth. -/
theorem closed_contains_of_layer_generation
    {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (closedU : IsClosed (U : Set G))
    (L : ℕ → Set G) (ℓ : ℕ) (b : ι → G) (hb : ∀ i, b i ∈ U)
    (small : ∀ V : Set G, IsOpen V → (1 : G) ∈ V → ∃ n, L n ⊆ V)
    (gen : ∀ n, ∀ r ∈ L n,
      ∃ c ∈ Subgroup.closure (Set.range (fun i => b i ^ (ℓ ^ n))),
        c⁻¹ * r ∈ L (n + 1)) :
    L 0 ⊆ (U : Set G) := by
  intro x hx
  have approx (n : ℕ) : ∃ u ∈ U, u⁻¹ * x ∈ L n := by
    induction n with
    | zero => exact ⟨1, U.one_mem, by simpa using hx⟩
    | succ n ih =>
      obtain ⟨u, hu, hr⟩ := ih
      obtain ⟨c, hc, hnext⟩ := gen n _ hr
      have sub : Subgroup.closure (Set.range (fun i => b i ^ (ℓ ^ n))) ≤ U := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact U.pow_mem (hb i) _
      exact ⟨u * c, U.mul_mem hu (sub hc), by simpa [mul_assoc] using hnext⟩
  by_contra out
  have cont : Continuous (fun r : G => x * r⁻¹) :=
    continuous_const.mul continuous_id.inv
  obtain ⟨n, hn⟩ := small _ (closedU.isOpen_compl.preimage cont)
    (by simpa using out)
  obtain ⟨u, hu, hr⟩ := approx n
  have h : x * (u⁻¹ * x)⁻¹ ∉ U := hn hr
  exact h (by simpa [← mul_assoc] using hu)

end Q473.Closed2194
