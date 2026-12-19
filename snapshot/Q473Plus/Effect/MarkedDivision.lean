import Q473Plus.Effect.MarkingFixed
import Q473Plus.Effect.DivisionField
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
variable {K : Type} [Field K] [NumberField K]
theorem marked_division_field {A : AbelianVariety K} (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (N : ℕ) (hn : 0 < N)
    (analytic : GeometricUniformisation) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      FiniteDimensional ℚ (rationalField F) ∧ IsGalois (rationalField F) (AlgebraicClosure K) ∧
      Module.finrank ℚ (rationalField F) ≤
        Module.finrank ℚ K * Nat.card (Fin (2*A.dim) → Fin (2*A.dim) → ZMod N) ∧
      ∀ a : AlgebraicClosure K ≃ₐ[rationalField F] AlgebraicClosure K,
        ∀ x : ↥(division P.variety.Points N), restrictLevel F a • x.val = x.val := by
  obtain ⟨F,hF,fixed,hd⟩ := division_field A N hn analytic
  refine ⟨F,hF,rationalField_finite F,rationalField_galois F,?_,?_⟩
  · rw [rationalField_degree]
    exact Nat.mul_le_mul_left _ hd
  · intro a
    exact product_fixing P N _ (product_fixing B N _ (fixed _ (restrictLevel_mem F a)))
end Q473Plus.Effect.RankTables
