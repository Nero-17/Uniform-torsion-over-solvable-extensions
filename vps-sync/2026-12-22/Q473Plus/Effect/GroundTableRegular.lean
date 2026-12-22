import Q473Plus.Effect.FourthPowerTorsion
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.PolarBridge AlgebraicGeometry CornerTransport
open scoped TensorProduct
theorem ground_table_regular {K : Type} [Field K] [NumberField K]
    (comparison : ComplexComparisonAll) (ss : GroundSemisimplicity)
    (A : AbelianVariety K) {k : ℕ} (D : Coordinates (1 : groundOrder A) k) :
    (tableTrace (regularCoefficients D)).det ≠ 0 := by
  let F : IntermediateField K (AlgebraicClosure K) := ⊥
  let : NumberField F := NumberField.of_module_finite K F
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap F)
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalFieldRingEquiv F B).toIntAlgEquiv
  have : IsSemisimpleRing (ℚ ⊗[ℤ] ↥(fixedEndRing A ⊥)) :=
    e.toRingEquiv.isSemisimpleRing_iff.mp (ss B.variety)
  obtain ⟨_, _, _, _, _, _, _, free, finite⟩ :=
    fixedRational (IntegralComparison.actions comparison.integral) A F
  have equiv (U V : Subring (AddMonoid.End A.Points)) (h : U = V) : Nonempty (↥U ≃+* ↥V) := by
    subst V
    exact ⟨RingEquiv.refl _⟩
  obtain ⟨φ⟩ := equiv _ _ (ground_fixed A).symm
  rw [← pull_table φ D]
  exact semisimple_table_nondegenerate _
end Q473Plus.Effect.RankTables
