import TraceBetti07

namespace Q473Plus.Lie.Primes
open Matrix

theorem trace_betti_total08 {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {E E' : Subalgebra ℂ (Matrix N N ℂ)} {e u : I → Matrix N N ℂ}
    (hb : TraceBases E e u) (P Q : Matrix N N ℂ) (inv : Q * P = 1)
    (image : (E' : Set (Matrix N N ℂ)) = (fun a => P * a * Q) '' (E : Set _))
    {n : ℕ} {d : Fin n → ℕ} (m : Fin n → ℕ)
    (A : ∀ i, Fin (d i) → Matrix N N ℂ)
    (total : ∑ i, ∑ a, A i a = 1)
    (diag : ∀ i a, (A i a).trace = (m i : ℂ)) :
    TraceBases E' (fun t => P * e t * Q) (fun t => P * u t * Q) ∧
    (∑ i, ∑ a, P * A i a * Q) = 1 ∧
    (∀ i a, (P * A i a * Q).trace = (m i : ℂ)) ∧
    (∑ i, d i * m i) = Fintype.card N := by
  have moved : (∑ i, ∑ a, P * A i a * Q) = 1 := by
    have unit : (1 : Matrix N N ℂ) ∈ (E' : Set _) := E'.one_mem
    rw [image] at unit
    obtain ⟨X, _, hX⟩ := unit
    change P * X * Q = 1 at hX
    have right : P * Q = 1 := by
      calc
        P * Q = P * Q * (P * X * Q) := by rw [hX, mul_one]
        _ = 1 := by rw [← mul_assoc, ← mul_assoc, mul_assoc P Q P, inv, mul_one, hX]
    rw [← right]
    simpa only [Finset.mul_sum, Finset.sum_mul, mul_one] using
      congrArg (fun X : Matrix N N ℂ => P * X * Q) total
  have tr (i : Fin n) (a : Fin (d i)) : (P * A i a * Q).trace = (m i : ℂ) := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, inv, one_mul, diag]
  refine ⟨trace_betti_same_basis07 hb P Q inv image, moved, tr, ?_⟩
  have hc := congrArg Matrix.trace moved
  simp only [Matrix.trace_sum, tr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Matrix.trace_one] at hc
  exact_mod_cast hc

#print axioms trace_betti_total08
end Q473Plus.Lie.Primes
