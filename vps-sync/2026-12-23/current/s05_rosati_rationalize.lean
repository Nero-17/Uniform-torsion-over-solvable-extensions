import Mathlib

theorem rosati_rationalize {E A H : Type*} [Ring E] [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : E →+* A) (ρ : A →+* Module.End ℝ H) (σ : E → E)
    (clearDen : ∀ x : A, ∃ n : ℕ, n ≠ 0 ∧ ∃ e : E, n • x = ι e)
    (faith : Function.Injective (ρ.comp ι))
    (adj : ∀ e u v, inner ℝ (ρ (ι e) u) v = inner ℝ u (ρ (ι (σ e)) v)) :
    Function.Injective ρ ∧ ∃ τ : A → A,
      (∀ x u v, inner ℝ (ρ x u) v = inner ℝ u (ρ (τ x) v)) ∧
      ∀ e, τ (ι e) = ι (σ e) := by
  have inj : Function.Injective ρ := by
    intro x y h
    obtain ⟨n, hn, e, he⟩ := clearDen (x - y)
    have ez : e = 0 := by
      apply faith
      change ρ (ι e) = ρ (ι 0)
      rw [← he, map_nsmul, map_sub, h, sub_self, smul_zero, map_zero, map_zero]
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    rw [ez, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at he
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hnq)
  have existsAdj (x : A) : ∃ y : A, ∀ u v, inner ℝ (ρ x u) v = inner ℝ u (ρ y v) := by
    obtain ⟨n, hn, e, he⟩ := clearDen x
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    let y := (n : ℚ)⁻¹ • ι (σ e)
    have hy : n • y = ι (σ e) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ]
      exact smul_inv_smul₀ hnq _
    refine ⟨y, ?_⟩
    intro u v
    have h := adj e u v
    rw [← he, ← hy, map_nsmul, map_nsmul] at h
    change inner ℝ (n • ρ x u) v = inner ℝ u (n • ρ y v) at h
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      real_inner_smul_left, real_inner_smul_right] at h
    exact mul_left_cancel₀ hnr h
  choose τ hτ using existsAdj
  refine ⟨inj, τ, hτ, ?_⟩
  intro e
  apply inj
  apply LinearMap.ext
  intro v
  let z := ρ (τ (ι e)) v - ρ (ι (σ e)) v
  have hz : inner ℝ z z = 0 := by
    change inner ℝ z (ρ (τ (ι e)) v - ρ (ι (σ e)) v) = 0
    rw [inner_sub_right, ← hτ, adj, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)

#print axioms rosati_rationalize
