import Q473Plus.Effect.ProperValuationChart
import Q473Plus.Effect.FunctionFieldFG
import Q473Plus.Effect.DeterminantNorm
import Q473Plus.Effect.ValuativeCharts
import Q473Plus.Effect.CanonicalTransitionAtlas
import Q473Plus.Effect.AtlasException
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module UniformBombieriLang.BirationalTypes
variable {X : Scheme.{0}} [IsIntegral X] {K J : Type} [Field K] [CharZero K]
  (π : X ⟶ Spec (CommRingCat.of K)) [Smooth π] [IsProper π] [X.IsSeparated]

set_option maxHeartbeats 3600000 in
set_option synthInstance.maxSize 1800 in
theorem valuative_model [Finite J] (U : J → X.Opens) (av : ∀ i, IsAffineOpen (U i))
    (cover : iSup U = ⊤) (empty : emptyLogReference π) :
    letI := baseField π
    let n := finrank X.functionField (KaehlerDifferential K X.functionField)
    0 < n → (∃ D, fixedCanonical π D ∧ ratioDimension π D = n) →
    GeneralType K X.functionField := by
  letI := baseField π
  let n := finrank X.functionField (KaehlerDifferential K X.functionField)
  intro dimN hn gen
  obtain ⟨D,can,big⟩ := gen
  obtain ⟨I,fin,W,ne,aff,cov,_,h⟩ := canonical_transition_atlas π U av cover D can
  letI : ∀ i, Algebra K Γ(X,W i) := fun i => (baseRing π (W i)).toAlgebra
  letI : ∀ i, IsScalarTower K Γ(X,W i) X.functionField := fun _ => affine_base_tower π
  letI : ∀ i, IsFractionRing Γ(X,W i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (aff i)
  letI : ∀ i j, Nonempty (W i ⊓ W j : X.Opens) := fun _ _ => affine_meet_nonempty
  obtain ⟨b,x,hx,a,ha,det⟩ := h
  obtain ⟨left⟩ := fixedLog_iso π empty a.line ha
  obtain ⟨right⟩ := fixedLog_iso π empty D can
  have dim := (ratioDimension_iso π (left.symm ≪≫ right)).trans big
  have hp (i : I) : genericPoint X ∈ W i :=
    ((genericPoint_spec X).mem_open_set_iff (W i).isOpen).mpr (by simpa using ne i)
  obtain ⟨j,_⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show genericPoint X ∈ iSup W from cov.symm ▸ (show genericPoint X ∈ (⊤ : X.Opens) from trivial))
  let B := fun i => overlapBasis X.functionField (nonZeroDivisors Γ(X,W i)) (b i)
  refine general_of_charts π a.line W a.triv hp (fun i => frameRatio (B i) (B j))
    (determinant_norm a hp B (B j) det) j hn dim (function_field_fg π) (function_field_trdeg π) (B j) ?_
    (proper_valuation_chart π W (fun z => TopologicalSpace.Opens.mem_iSup.mp (by rw [cov]; trivial)))
  intro i
  refine ⟨fun l => algebraMap Γ(X,W i) X.functionField (x i l),fun l => ⟨x i l,rfl⟩,?_⟩
  have eq : (fun l => KaehlerDifferential.D K X.functionField
      (algebraMap Γ(X,W i) X.functionField (x i l))) = ⇑(B i) :=
    funext fun l => (overlapBasis_D X.functionField (nonZeroDivisors Γ(X,W i)) (b i) (x i) (hx i) l).symm
  rw [eq]
  exact ((B i).det_mul_det (B j) (B i)).trans (B i).det_self
end Q473Plus.Effect.Payload
