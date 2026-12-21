import K07

namespace Q473.Audit.K07

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem tower_of_residues (Λ : AddSubgroup V) (ℓ : ℕ) (hp : ℓ ≠ 0)
    (x : ℕ → Λ)
    (hx : ∀ j, ∃ y : Λ, x (j + 1) = x j + (ℓ ^ j) • y) :
    (∀ j, ℓ • period Λ ℓ (j + 1) (x (j + 1)) = period Λ ℓ j (x j)) ∧
    (∀ j, (ℓ ^ j) • period Λ ℓ j (x j) = 0) := by
  have step : ∀ j, ℓ • period Λ ℓ (j + 1) (x (j + 1)) =
      period Λ ℓ j (x j) := by
    intro j
    rw [multiply Λ ℓ j hp]
    obtain ⟨y, hy⟩ := hx j
    rw [hy, representative Λ ℓ j hp]
  refine ⟨step, ?_⟩
  intro j
  induction j with
  | zero =>
    simp only [period, pow_zero, inv_one, one_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (x 0).property
  | succ j ih =>
    rw [pow_succ, mul_smul, step j]
    exact ih

theorem tower_surjective_at_level (Λ : AddSubgroup V) (ℓ : ℕ) (hp : ℓ ≠ 0)
    (j : ℕ) (z : V ⧸ Λ) (hz : (ℓ ^ j) • z = 0) :
    ∃ x : Λ, period Λ ℓ j x = z ∧
      ∀ i, ℓ • period Λ ℓ (i + 1) x = period Λ ℓ i x := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective Λ z
  rw [← map_nsmul] at hz
  have hv : (ℓ ^ j) • v ∈ Λ := (QuotientAddGroup.eq_zero_iff _).mp hz
  refine ⟨⟨_, hv⟩, ?_, fun i => multiply Λ ℓ i hp _⟩
  change QuotientAddGroup.mk' Λ
    ((((ℓ : ℚ) ^ j)⁻¹) • ((ℓ ^ j) • v)) = QuotientAddGroup.mk' Λ v
  have hn : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, inv_smul_smul₀ (pow_ne_zero j hn)]

end Q473.Audit.K07
