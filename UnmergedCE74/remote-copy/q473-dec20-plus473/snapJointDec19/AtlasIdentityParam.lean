import CommonSpecialize

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Payload

theorem identityParam_spec {K L Ω : Type} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] [Infinite L]
    {b c : ℕ} (y : Fin c → L) (p : Formula K (Fin b ⊕ Fin c)) :
    holds id (.all b (.atom (.zero p))) (algebraMap L Ω ∘ y) ↔
      (specializeGraphParameter y p).poly id = 0 := by
  simp only [holds, Test.holds, eval_specializeGraphParameter]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← aeval_eq_eval, expression_aeval]
    apply (algebraMap L Ω).injective
    rw [map_zero]
    change Algebra.ofId L Ω (chartExpression x (specializeGraphParameter y p)) = 0
    rw [ring_expression_map]
    exact h _
  · intro h x
    rw [← expression_aeval, h, map_zero]

#print axioms identityParam_spec
end Q473Plus.Effect.Atlas.Query
