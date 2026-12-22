import Q473Plus.Lie.AlgebraSplit

namespace Q473Plus.Effect.Swap
open Q473Plus.Lie.Primes Matrix

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    {E : Subalgebra ℂ (Matrix N N ℂ)} {e dual : I → Matrix N N ℂ}
    (h : TraceBases E e dual)

noncomputable def casimir (e dual : I → Matrix N N ℂ) :=
  ∑ t, pairMatrix (e t) (dual t)

include h in
theorem casimir_sandwich (A B : Matrix N N ℂ) (ha : A ∈ E) :
    casimir e dual * pairMatrix A B = ∑ s, pairMatrix (e s) (A * dual s * B) := by
  have entry (s : I) (j b : N) :
      ∑ t, (e t * A * dual s).trace * (dual t * B) j b = (A * dual s * B) j b := by
    have prod (M : Matrix N N ℂ) : (M * B) j b = ∑ l, M j l * B l b := Matrix.mul_apply
    simp only [prod,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [← mul_assoc,← Finset.sum_mul]
    have eq (t : I) : (e t * A * dual s).trace = (A * dual s * e t).trace := by
      rw [Matrix.mul_assoc,trace_mul_comm]
    simp only [eq,h.expand_dual _ (E.mul_mem ha (h.dual_mem s))]
  unfold casimir
  rw [Finset.sum_mul]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [pairMatrix_mul]
  simp only [Matrix.sum_apply,pairMatrix,Matrix.of_apply]
  conv_lhs =>
    arg 2
    ext t
    rw [← h.expand _ (E.mul_mem (h.basis_mem t) ha) i a,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← entry s j b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

include h in
theorem casimir_off (A B : Matrix N N ℂ) (ha : A ∈ E)
    (off : ∀ X ∈ E, A * X * B = 0) :
    casimir e dual * pairMatrix A B = 0 := by
  rw [casimir_sandwich h A B ha]
  apply Finset.sum_eq_zero
  intro s _
  rw [off _ (h.dual_mem s)]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [pairMatrix]

include h in
theorem casimir_same (A B X Y : Matrix N N ℂ)
    (ha : A ∈ E) (hy : Y ∈ E) (hby : B * Y = Y) (hya : Y * A = Y)
    (hxy : X * Y = A) (ht : A.trace ≠ 0)
    (corner : ∀ Z ∈ E, ∃ c : ℂ, A * Z * B = c • X) :
    casimir e dual * pairMatrix A B = A.trace⁻¹ • pairMatrix Y X := by
  have mul (s : I) : A * dual s * B = (A.trace⁻¹ * (Y * dual s).trace) • X := by
    obtain ⟨c,hc⟩ := corner _ (h.dual_mem s)
    have eq : (Y * dual s).trace = c * A.trace := by
      calc
        _ = (A * dual s * B * Y).trace := by
          rw [Matrix.mul_assoc _ B,hby,trace_mul_comm (A * dual s) Y,← Matrix.mul_assoc,hya]
        _ = _ := by rw [hc,smul_mul_assoc,hxy,trace_smul,smul_eq_mul]
    rw [hc,eq,mul_comm c,inv_mul_cancel_left₀ ht]
  rw [casimir_sandwich h A B ha]
  ext ⟨i,j⟩ ⟨a,b⟩
  simp only [Matrix.sum_apply,pairMatrix,Matrix.of_apply,mul,Matrix.smul_apply,smul_eq_mul]
  rw [← h.expand Y hy i a,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

end Q473Plus.Effect.Swap
