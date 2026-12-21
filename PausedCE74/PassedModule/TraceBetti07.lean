import Q473Plus.Lie.TraceRank

namespace Q473Plus.Lie.Primes
open Matrix
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]

private theorem betti_expand07 (P Q : Matrix N N ℂ) (inv : Q * P = 1)
    (e u : I → Matrix N N ℂ) (a : Matrix N N ℂ)
    (exp : ∀ i j, ∑ t, (a * u t).trace * e t i j = a i j) :
    ∀ i j, ∑ t, ((P * a * Q) * (P * u t * Q)).trace * (P * e t * Q) i j =
      (P * a * Q) i j := by
  have tr (t : I) : ((P * a * Q) * (P * u t * Q)).trace = (a * u t).trace := by
    rw [show (P * a * Q) * (P * u t * Q) = P * (a * u t * Q) by
      simp only [← mul_assoc]
      rw [mul_assoc (P * a) Q P, inv, mul_one]]
    rw [Matrix.trace_mul_comm, mul_assoc _ Q P, inv, mul_one]
  have ex : ∑ t, (a * u t).trace • e t = a := by
    ext i j
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using exp i j
  have moved := congrArg (fun X => P * X * Q) ex
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at moved
  intro i j
  simp only [tr]
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun X : Matrix N N ℂ => X i j) moved

theorem trace_betti_same_basis07 {E E' : Subalgebra ℂ (Matrix N N ℂ)}
    {e u : I → Matrix N N ℂ} (hb : TraceBases E e u)
    (P Q : Matrix N N ℂ) (inv : Q * P = 1)
    (image : (E' : Set (Matrix N N ℂ)) = (fun a => P * a * Q) '' (E : Set _)) :
    TraceBases E' (fun t => P * e t * Q) (fun t => P * u t * Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    change P * e t * Q ∈ (E' : Set _)
    rw [image]
    exact ⟨e t, hb.basis_mem t, rfl⟩
  · intro t
    change P * u t * Q ∈ (E' : Set _)
    rw [image]
    exact ⟨u t, hb.dual_mem t, rfl⟩
  · intro a ha
    change a ∈ (E' : Set _) at ha
    rw [image] at ha
    obtain ⟨x,hx,rfl⟩ := ha
    exact betti_expand07 P Q inv e u x (hb.expand x hx)
  · intro a ha
    change a ∈ (E' : Set _) at ha
    rw [image] at ha
    obtain ⟨x,hx,rfl⟩ := ha
    exact betti_expand07 P Q inv u e x (hb.expand_dual x hx)

end Q473Plus.Lie.Primes
