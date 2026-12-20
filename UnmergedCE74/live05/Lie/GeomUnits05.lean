import TraceUnitBases

namespace Q473Plus.Lie.Primes
open Matrix
variable {n : ℕ} {d : Fin n → ℕ} {N : Type} [Fintype N] [DecidableEq N]

noncomputable def geomUnit05
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (i : Fin n) (a b : Fin (d i)) : Matrix N N ℂ :=
  ρ (Pi.single i (Matrix.single a b (1 : ℂ)))

theorem geomUnit05_mul
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (i : Fin n) (a b c k : Fin (d i)) :
    geomUnit05 ρ i a b * geomUnit05 ρ i c k =
      if b = c then geomUnit05 ρ i a k else 0 := by
  unfold geomUnit05
  rw [← map_mul]
  by_cases h : b = c
  · subst c
    rw [if_pos rfl]
    apply congrArg ρ
    funext j
    by_cases hj : j = i
    · subst j
      ext r s
      simp only [Pi.mul_apply, Pi.single_eq_same, Matrix.mul_apply]
      rw [Finset.sum_eq_single b]
      · by_cases hr : a = r <;> by_cases hs : k = s <;> simp [Matrix.single_apply, hr, hs, eq_comm]
      · intro l _ hl
        simp [Matrix.single_apply, hl, Ne.symm hl]
      · simp
    · simp [Pi.single_eq_of_ne hj]
  · rw [if_neg h, ← map_zero ρ]
    apply congrArg ρ
    funext j
    by_cases hj : j = i
    · subst j
      ext r s
      simp only [Pi.mul_apply, Pi.single_eq_same, Pi.zero_apply, Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl : l = b
      · subst l
        simp [Matrix.single_apply, h, Ne.symm h]
      · simp [Matrix.single_apply, hl, Ne.symm hl]
    · simp [Pi.single_eq_of_ne hj]

theorem geomUnit05_orth
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (i j : Fin n) (h : i ≠ j) (a b : Fin (d i)) (c k : Fin (d j)) :
    geomUnit05 ρ i a b * geomUnit05 ρ j c k = 0 := by
  unfold geomUnit05
  rw [← map_mul, ← map_zero ρ]
  apply congrArg ρ
  funext r
  by_cases hr : r = i
  · subst r
    simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hr]

theorem geomUnit05_bases
    (ρ : (∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) →ₐ[ℂ] Matrix N N ℂ)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (diag : ∀ i a, (geomUnit05 ρ i a a).trace = (m i : ℂ))
    (sp : ∀ x ∈ ρ.range, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • geomUnit05 ρ t.1 t.2.1 t.2.2) :
    TraceBases ρ.range
      (fun t : Σ i, Fin (d i) × Fin (d i) => geomUnit05 ρ t.1 t.2.1 t.2.2)
      (fun t => (m t.1 : ℂ)⁻¹ • geomUnit05 ρ t.1 t.2.2 t.2.1) :=
  trace_unit_bases_ce74 ρ.range (geomUnit05 ρ) m hm (geomUnit05_mul ρ)
    (geomUnit05_orth ρ) diag (fun i a b => ⟨Pi.single i (Matrix.single a b 1), rfl⟩) sp

end Q473Plus.Lie.Primes

