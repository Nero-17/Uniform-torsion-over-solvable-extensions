import GeomUnits05

namespace Q473Plus.Lie.Primes
open Matrix
variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

theorem geomSpan06_expand (x : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    x = ∑ t : Σ i, Fin (d i) × Fin (d i),
      x t.1 t.2.1 t.2.2 • (Pi.single t.1 (Matrix.single t.2.1 t.2.2 (1 : ℂ)) :
        ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  rw [Fintype.sum_sigma]
  funext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    ext a b
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single_apply]
      · intro k _ hk
        simp [Matrix.single_apply, hk, Ne.symm hk]
      · simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro k _
      simp [Matrix.single_apply, hj, Ne.symm hj]
    · simp
  · intro j _ hj
    simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

variable (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)

theorem geomSpan06_range (x : Matrix N N ℂ) (hx : x ∈ ρ.range) :
    ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • geomUnit05 ρ t.1 t.2.1 t.2.2 := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨fun t => y t.1 t.2.1 t.2.2, ?_⟩
  have h := congrArg ρ (geomSpan06_expand y)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem geomSpan06_one :
    (∑ i, ∑ a : Fin (d i), geomUnit05 ρ i a a) = 1 := by
  have h := congrArg ρ (geomSpan06_expand (d := d) 1)
  simp only [map_one, map_sum, map_smul, Fintype.sum_sigma, Fintype.sum_prod_type,
    Pi.one_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul] at h
  simpa [geomUnit05, apply_ite] using h.symm

theorem geomSpan06_bases (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (diag : ∀ i a, (geomUnit05 ρ i a a).trace = (m i : ℂ)) :
    TraceBases ρ.range
      (fun t : Σ i, Fin (d i) × Fin (d i) => geomUnit05 ρ t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • geomUnit05 ρ t.1 t.2.2 t.2.1) :=
  geomUnit05_bases ρ m hm diag (geomSpan06_range ρ)

end Q473Plus.Lie.Primes

