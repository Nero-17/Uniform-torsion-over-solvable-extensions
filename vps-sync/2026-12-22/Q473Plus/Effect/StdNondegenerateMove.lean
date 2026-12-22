import Q473Plus.Effect.ConeDegree

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem nondegenerate_move [IsAlgClosed Ω]
    (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω))
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (h : ∀ u : Fin r → Ω, (∑ j, u j • X ((0 : Fin 1), j)) ∈ P → ∀ i, u i = 0) :
    ∀ u : Fin r → Ω, (∑ j, u j • X ((0 : Fin 1), j)) ∈
      Ideal.map (framePull 1 f).toRingHom P → ∀ i, u i = 0 := by
  intro u hu
  let L := ∑ j, u j • (X ((0 : Fin 1), j) : MvPolynomial (Fin 1 × Fin r) Ω)
  have inv : (framePull 1 f.symm).toRingHom.comp (framePull 1 f).toRingHom =
      RingHom.id (MvPolynomial (Fin 1 × Fin r) Ω) := by
    apply RingHom.ext
    exact framePull_inverse f
  have back := Ideal.mem_map_of_mem (framePull 1 f.symm).toRingHom hu
  rw [Ideal.map_map, inv, Ideal.map_id] at back
  let v := fun i : Fin r => ∑ j, u j * f (Pi.single i 1) j
  have eq : framePull 1 f.symm L = ∑ i, v i • X ((0 : Fin 1), i) := by
    have sm (a : Ω) (p : MvPolynomial (Fin 1 × Fin r) Ω) : a • p = C a * p := by
      rw [Algebra.smul_def] <;> rfl
    simp only [L, v, framePull, map_sum, map_smul, aeval_X, LinearEquiv.symm_symm]
    simp only [sm, map_sum, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [Finset.sum_comm]
  change framePull 1 f.symm L ∈ P at back
  rw [eq] at back
  have zero : framePull 1 f.symm L = 0 := by
    rw [eq]
    simp [h v back]
  have hl : L = 0 := by
    rw [← framePull_inverse f.symm L, zero, map_zero]
  intro i
  have he := congrArg (aeval (fun j : Fin 1 × Fin r => (Pi.single i 1 : Fin r → Ω) j.2)) hl
  simpa [L, map_smul, Pi.single_apply] using he

end Q473Plus.Effect.Atlas.Query


