import Q473Plus.Effect.SymImageTransform
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

noncomputable def frameHyperplane (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (h : Fin r → Ω) (j : Fin r) : Ω :=
  ∑ i, h i * f.symm (Pi.single j 1) i

theorem symPull_hyperplane (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : Fin r → Ω) :
    symPull f (∑ i, C (h i) * X i) = ∑ j, C (frameHyperplane f h j) * X j := by
  simp only [symPull, map_sum, map_mul, aeval_C, aeval_X, Finset.mul_sum,
    frameHyperplane, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm] <;> rfl

theorem frameHyperplane_ne_zero (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (h : Fin r → Ω) (hh : h ≠ 0) : frameHyperplane f h ≠ 0 := by
  intro hz
  apply hh
  funext i
  have e := symPull_eval f (f (Pi.single i 1)) (∑ j, C (h j) * X j)
  rw [symPull_hyperplane, hz, f.symm_apply_apply] at e
  simpa [Pi.single_apply] using e.symm

theorem hyperplane_span_of_unit {D : Type*} [CommRing D]
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) (h : Fin r → Ω)
    (src dst : MvPolynomial (Fin r) Ω →+* D) (u : Dˣ)
    (coeff : ∀ a, src (C a) = dst (C a))
    (coords : ∀ i, src (X i) = (u : D) * dst (∑ j, C (f.symm (Pi.single j 1) i) * X j)) :
    Ideal.span {src (∑ i, C (h i) * X i)} =
      Ideal.span {dst (∑ j, C (frameHyperplane f h j) * X j)} := by
  have e : src (∑ i, C (h i) * X i) =
      (u : D) * dst (∑ j, C (frameHyperplane f h j) * X j) := by
    rw [← symPull_hyperplane, map_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, coeff, coords]
    simp only [symPull, map_mul, aeval_C, aeval_X]
    exact mul_left_comm _ _ _
  rw [e]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(u : D), mul_comm _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(↑u⁻¹ : D), by rw [mul_comm (u : D), mul_assoc]; simp⟩

end Q473Plus.Effect.Atlas.Query


