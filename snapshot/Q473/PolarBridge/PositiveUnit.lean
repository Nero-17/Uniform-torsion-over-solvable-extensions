import Q473.PolarBridge.IntegralUnit
import Q473.PolarBridge.IntegralBetti
import Q473.PolarBridge.Classifier

noncomputable section
namespace Q473.PolarBridge.BettiComparison
open Q473.Polar Matrix

variable {R ι : Type} [Ring R] [Fintype ι] [DecidableEq ι]

private theorem inj_block (ρ : R →+* Matrix ι ι ℝ) (hi : Function.Injective ρ) :
    Function.Injective (blockRealization ρ) := by
  intro A B h
  apply Matrix.ext
  intro i j
  apply hi
  apply Matrix.ext
  intro a b
  fin_cases i <;> fin_cases j
  · exact congrArg (fun M => M (Sum.inl a) (Sum.inl b)) h
  · exact congrArg (fun M => M (Sum.inl a) (Sum.inr b)) h
  · exact congrArg (fun M => M (Sum.inr a) (Sum.inl b)) h
  · exact congrArg (fun M => M (Sum.inr a) (Sum.inr b)) h

private theorem block_integral_basis (ρ : R →+* Matrix ι ι ℝ)
    (B C : Matrix ι ι ℝ) (inv : C * B = 1)
    (conj : ∀ x, ∃ A : Matrix ι ι ℤ, ρ x = B * A.map (algebraMap ℤ ℝ) * C) :
    ∃ B' C' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, C' * B' = 1 ∧
      ∀ x, ∃ A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ,
      blockRealization ρ x = B' * A.map (algebraMap ℤ ℝ) * C' := by
  refine ⟨fromBlocks B 0 0 B, fromBlocks C 0 0 C, ?_, ?_⟩
  · simp [fromBlocks_multiply, inv]
  · intro x
    choose A hA using conj
    refine ⟨fromBlocks (A (x 0 0)) (A (x 0 1)) (A (x 1 0)) (A (x 1 1)), ?_⟩
    have hm (a b c d : Matrix ι ι ℤ) :
        (fromBlocks a b c d).map (algebraMap ℤ ℝ) =
          fromBlocks (a.map (algebraMap ℤ ℝ)) (b.map (algebraMap ℤ ℝ))
            (c.map (algebraMap ℤ ℝ)) (d.map (algebraMap ℤ ℝ)) := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;> rfl
    change fromBlocks (ρ (x 0 0)) (ρ (x 0 1)) (ρ (x 1 0)) (ρ (x 1 1)) = _
    rw [hm]
    simp [fromBlocks_multiply, hA]

variable [StarRing R] {N : ℕ} (D : BettiComparison R N)

/-- A valid form acts as a self-adjoint automorphism of the integral
fourth power, before applying the geometric polarization criterion. -/
theorem valid_automorphism (H : FourMatrix R) (h : Valid D.realAction H) :
    star H = H ∧ IsUnit H := by
  let _ := D.ring
  let _ := D.starA
  have hi : Function.Injective D.realAction :=
    (bettiReal_injective D.rat D.ρ D.B D.C D.inverse D.conjugate D.faithful).comp D.hinj
  have hi₄ := inj_block _ (inj_block _ hi)
  have hs (x : R) : D.realAction (star x) = (D.realAction x)ᵀ :=
    (congrArg D.ρ (D.hstar x)).trans (D.hρ (D.f x))
  constructor
  · apply hi₄
    rw [blockRealization_star _ (blockRealization_star _ hs)]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.1.isHermitian.eq
  · have hc (x : R) : ∃ A : Matrix (Fin N) (Fin N) ℤ,
        D.realAction x = D.B * A.map (algebraMap ℤ ℝ) * D.C := by
      refine ⟨D.integralMatrices x, (D.conjugate (D.f x)).trans ?_⟩
      have he : (D.rat (D.f x)).map (fun q : ℚ => (q : ℝ)) =
          (D.integralMatrices x).map (algebraMap ℤ ℝ) := by
        apply Matrix.ext
        intro i j
        change (D.rat (D.f x) i j : ℝ) = (D.integralEntry x i j : ℝ)
        rw [(D.lattice x i j).choose_spec, Rat.cast_intCast]
        rfl
      rw [he]
    obtain ⟨B, C, inv, hc'⟩ := block_integral_basis _ D.B D.C D.inverse hc
    obtain ⟨B', C', inv', hc''⟩ := block_integral_basis _ B C inv hc'
    obtain ⟨A, hA⟩ := hc'' H
    exact unit_of_real_det _ hi₄ H A B' C' inv' hA h.2

end Q473.PolarBridge.BettiComparison
end
