import Legendre473GlueBase

noncomputable section
namespace Q473.Legendre473
open MvPolynomial

universe u
variable {K : Type u} [CommRing K] [Algebra ℚ K]
variable (b : Bool) (a c : K) (h : aeval ![a, c] (equation b) = 0)

def chartEval : Chart b →ₐ[ℚ] K :=
  Ideal.Quotient.liftₐ _ (aeval ![a, c]) (by
    have hker : Ideal.span {equation b} ≤
        RingHom.ker (aeval ![a, c] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact h
    intro p hp
    exact hker hp)

@[simp] theorem chartEval_x : chartEval b a c h (x b) = a := by
  change aeval ![a, c] (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) = a
  rw [aeval_X]
  rfl

@[simp] theorem chartEval_y : chartEval b a c h (y b) = c := by
  change aeval ![a, c] (X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ) = c
  rw [aeval_X]
  rfl

theorem chartEval_unique (f : Chart b →ₐ[ℚ] K)
    (hx : f (x b) = a) (hy : f (y b) = c) : f = chartEval b a c h := by
  have he : f.comp (chartQuot b) = (chartEval b a c h).comp (chartQuot b) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact hx.trans (chartEval_x b a c h).symm
    · exact hy.trans (chartEval_y b a c h).symm
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun he p

end Q473.Legendre473
