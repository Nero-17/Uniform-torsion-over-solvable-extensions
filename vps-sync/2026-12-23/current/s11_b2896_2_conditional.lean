import Mathlib

namespace Q473.B2896Two

/-- Convergence is expressed by stabilization of images at each finite
level. Separation is closedness of the product in the profinite topology.
The fibre is a transitive G-set with a marked coset. -/
theorem finiteLevels {G I X : Type*} [Group G]
    (D H : Subgroup G) (A : ℕ → Subgroup G) (U : I → Subgroup G)
    (surj : ∀ n g, ∃ a ∈ A n, ∃ d ∈ D, g = a * d)
    (conv : ∀ j, ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ A n, ∃ h ∈ H, ∃ u ∈ U j, a = h * u)
    (closed : ∀ g : G, (∀ j, ∃ h ∈ H, ∃ u ∈ U j, ∃ d ∈ D, g = h * u * d) →
      ∃ h ∈ H, ∃ d ∈ D, g = h * d)
    (x : ℕ → X) (proper : Set X → Prop)
    (avoid : ∀ C, proper C → ∃ N : ℕ, ∀ n ≥ N, x n ∉ C)
    (F : I → Type*) [∀ j, MulAction G (F j)] (o : ∀ j, F j)
    (orbit : ∀ j (y : F j), ∃ g : G, g • o j = y)
    (stab : ∀ j, ∀ h ∈ H, ∀ u ∈ U j, (h * u) • o j = o j)
    (Y : I → Type*) (π : ∀ j, Y j → X) (bad : ∀ j, Set (Y j) → Prop)
    (lift : ∀ j n, (∀ a ∈ A n, a • o j = o j) → ∃ y, π j y = x n)
    (finiteMap : ∀ j C, bad j C → proper (π j '' C)) :
    (∀ g : G, ∃ h ∈ H, ∃ d ∈ D, g = h * d) ∧
    ∀ j, (∀ y z : F j, ∃ d ∈ D, d • y = z) ∧
      ∃ N : ℕ, (∀ n ≥ N, ∀ a ∈ A n, a • o j = o j) ∧
        (∀ n ≥ N, ∃ y, π j y = x n) ∧
        (∀ C, bad j C → ∃ n ≥ N, ∃ y, π j y = x n ∧ y ∉ C) := by
  have full : ∀ g : G, ∃ h ∈ H, ∃ d ∈ D, g = h * d := by
    intro g
    apply closed g
    intro j
    obtain ⟨N, hn⟩ := conv j
    obtain ⟨a, ha, d, hd, rfl⟩ := surj N g
    obtain ⟨h, hh, u, hu, rfl⟩ := hn N le_rfl a ha
    exact ⟨h, hh, u, hu, d, hd, rfl⟩
  refine ⟨full, ?_⟩
  intro j
  have reach : ∀ y : F j, ∃ d ∈ D, d • o j = y := by
    intro y
    obtain ⟨g, rfl⟩ := orbit j y
    obtain ⟨h, hh, d, hd, e⟩ := full g⁻¹
    have eg : g = d⁻¹ * h⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
    have fix : h⁻¹ • o j = o j := by
      simpa using stab j h⁻¹ (H.inv_mem hh) 1 (U j).one_mem
    exact ⟨d⁻¹, D.inv_mem hd, by rw [eg, mul_smul, fix]⟩
  constructor
  · intro y z
    obtain ⟨a, ha, rfl⟩ := reach y
    obtain ⟨b, hb, rfl⟩ := reach z
    exact ⟨b * a⁻¹, D.mul_mem hb (D.inv_mem ha), by rw [mul_smul, inv_smul_smul]⟩
  obtain ⟨N, hn⟩ := conv j
  have fixed : ∀ n ≥ N, ∀ a ∈ A n, a • o j = o j := by
    intro n hN a ha
    obtain ⟨h, hh, u, hu, rfl⟩ := hn n hN a ha
    exact stab j h hh u hu
  refine ⟨N, fixed, fun n h => lift j n (fixed n h), ?_⟩
  intro C hC
  obtain ⟨M, hm⟩ := avoid _ (finiteMap j C hC)
  obtain ⟨y, hy⟩ := lift j (max N M) (fixed _ (le_max_left _ _))
  exact ⟨max N M, le_max_left _ _, y, hy,
    fun h => hm _ (le_max_right _ _) ⟨y, h, hy⟩⟩

end Q473.B2896Two
