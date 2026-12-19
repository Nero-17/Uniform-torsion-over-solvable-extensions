import Q473Plus.Effect.ModelCoordinateField
import Q473Plus.Effect.FunctionFieldFG
namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory Q473Plus.Effect.Payload
variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k))

theorem model_rank_pos [LocallyOfFiniteType π] (na : ¬ Algebra.IsAlgebraic k F) :
    letI := baseField π
    (X.functionField ≃ₐ[k] F) →
      0 < Module.finrank X.functionField (KaehlerDifferential k X.functionField) := by
  let _ := baseField π
  intro e
  apply Nat.pos_of_ne_zero
  intro h
  apply na
  apply trdeg_eq_zero_iff.mp
  rw [← e.trdeg_eq, function_field_trdeg π, h, Nat.cast_zero]

theorem canonicalModel_of_proper [Smooth π] [IsProper π] (na : ¬ Algebra.IsAlgebraic k F)
    (empty : emptyLogReference π)
    (equiv : letI := baseField π; X.functionField ≃ₐ[k] F)
    (gen : letI := baseField π
           ∃ D, fixedCanonical π D ∧ ratioDimension π D =
             Module.finrank X.functionField (KaehlerDifferential k X.functionField)) :
    canonicalModel k F := by
  have sep : X.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from π]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace π
  let C := X.affineCover.finiteSubcover
  refine ⟨X, inferInstance, π, inferInstance, inferInstance, sep, C.I₀, inferInstance,
    fun i => (C.f i).opensRange, ?_, C.iSup_opensRange, empty, ⟨equiv⟩,
    model_rank_pos π na equiv, gen⟩
  intro i
  have : IsAffine (C.X i) := by
    unfold C
    erw [X.affineCover.finiteSubcover_X i]
    apply Scheme.isAffine_affineCover
  exact isAffineOpen_opensRange _
end Q473Plus.Effect.Atlas
