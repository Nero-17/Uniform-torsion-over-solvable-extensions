import AtlasStrat23Projection
namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial
variable {K B T L R : Type} [Field K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R]

theorem chart_base_compat (E : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) (y : B → L)
    (φ : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] R)
    (h : ∀ b, φ (Ideal.Quotient.mkₐ K (chartIdeal E g) (X (some (Sum.inl b)))) =
      algebraMap L R (y b)) (p : MvPolynomial B K) :
    φ (chartBaseMap E g p) = algebraMap L R (aeval y p) := by
  have eq : φ.comp (chartBaseMap E g) = (IsScalarTower.toAlgHom K L R).comp (aeval y) := by
    ext i
    simp only [chartBaseMap, AlgHom.comp_apply, rename_X, aeval_X]
    exact h i
  exact DFunLike.congr_fun eq p

#print axioms chart_base_compat
end Q473Plus.Effect.FiniteProof.Strat22
