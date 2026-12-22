import Q473Plus.Effect.ChartRadical

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {Ω : Type} [Field Ω] {r : ℕ}

theorem chart_gradient_power (P : Ideal (MvPolynomial (Fin 1 × Fin r) Ω)) (d : ℕ)
    (hom : P.IsHomogeneous (homogeneousSubmodule (Fin 1 × Fin r) Ω))
    (trunc : ∀ n ≥ d, ∀ f ∈ P, f.IsHomogeneous n → f ∈ degreeSpan P d)
    (z : Fin 1 × Fin r → Ω) (hz : z ∈ zeroLocus Ω P) (ne : z ≠ 0)
    (f : MvPolynomial (Fin 1 × Fin r) Ω) (hf : f ∈ P) :
    ∃ g ∈ degreeSpan P d, ∀ j, aeval z (pderiv j f) = aeval z (pderiv j g) := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact ne (funext h)
  let a : MvPolynomial (Fin 1 × Fin r) Ω := C ((z i ^ d)⁻¹) * X i ^ d
  have ha : aeval z a = 1 := by
    simp [a,hi]
  have hzero : aeval z f = 0 := (mem_zeroLocus_iff.mp hz) f hf
  refine ⟨a * f,?_,?_⟩
  · unfold a
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (chart_power_all P d hom trunc f hf i)
  · intro j
    rw [Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,ha,hzero,one_mul,zero_mul,add_zero]
end Q473Plus.Effect.Atlas.Query


