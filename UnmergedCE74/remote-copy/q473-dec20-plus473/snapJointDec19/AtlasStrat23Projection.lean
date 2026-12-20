import AtlasStrat23Model

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial

variable {K B T L : Type} [Field K] [Field L] [Algebra K L]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)

noncomputable def chartBaseMap : MvPolynomial B K →ₐ[K]
    (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :=
  (Ideal.Quotient.mkₐ K _).comp (rename (fun b => some (Sum.inl b)))

theorem chartPointProjection
    (x : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] L)
    (y : B → L)
    (h : ∀ b : B, x (Ideal.Quotient.mkₐ K (chartIdeal E g)
      (X (some (Sum.inl b)))) = y b) :
    x.comp (chartBaseMap E g) = aeval y := by
  ext b
  simp only [chartBaseMap, AlgHom.comp_apply, rename_X, aeval_X]
  exact h b

theorem chartPointProjection_apply
    (x : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] L)
    (p : MvPolynomial B K) :
    x (chartBaseMap E g p) = aeval (fun b : B =>
      x (Ideal.Quotient.mkₐ K (chartIdeal E g) (X (some (Sum.inl b))))) p :=
  DFunLike.congr_fun (chartPointProjection E g x _ (fun _ => rfl)) p

#print axioms chartPointProjection_apply
end Q473Plus.Effect.FiniteProof.Strat22
