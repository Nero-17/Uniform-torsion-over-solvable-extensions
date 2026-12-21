import DerivedInitial24

namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
variable {p d : ℕ} [Fact p.Prime]

theorem derived_initial_remainders50
    (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (X : Matrix (Fin d) (Fin d) ℤ_[p])
    (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (mem : ∀ m, u m ∈ D)
    (L Y Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p])
    (logarithm : ∀ m, L m = (p : ℤ_[p]) ^ r m • X +
      (p : ℤ_[p]) ^ (r m + m) • Y m)
    (exponential : ∀ m, (u m).val - 1 - L m =
      (p : ℤ_[p]) ^ (r m + m) • Z m) :
    ∃ A : ℕ → Matrix (Fin d) (Fin d) ℤ_[p],
      (∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • A m) ∧
      Tendsto A atTop (𝓝 X) ∧ Tendsto (fun m => (u m).val) atTop (𝓝 1) ∧
      Tendsto (fun m => ((u m)⁻¹).val) atTop (𝓝 1) ∧
      ∀ x : Fin d → ℤ_[p], (∀ g ∈ D, g.val *ᵥ x = x) → X *ᵥ x = 0 := by
  have eq : ∀ m, (u m).val - 1 =
      (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • (Y m + Z m)) := by
    intro m
    rw [smul_add, smul_smul, ← pow_add, smul_add]
    rw [sub_eq_iff_eq_add.mp (exponential m), logarithm m]
    abel
  obtain ⟨lim, one⟩ := derived_initial_limits24 X (fun m => Y m + Z m) r hr u eq
  refine ⟨_, eq, lim, one, derived_initial_inverse24 _ r hr u eq, ?_⟩
  intro x fixed
  exact derived_difference_ann24 D x fixed X _
    (fun m => ⟨u m, mem m, r m, eq m⟩) lim

end Q473Plus.Lie.Grid.Model
