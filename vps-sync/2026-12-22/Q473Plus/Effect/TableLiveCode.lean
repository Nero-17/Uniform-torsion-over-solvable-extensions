import Q473Plus.Effect.LiveInputCode
import Q473Plus.Effect.ProjectiveDenCheck
import Q473Plus.Effect.PivotUnitCode
import Q473Plus.Effect.LiveIndices
namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry
variable {I L : Type} [Fintype I] [Field L] [Encodable L] [DecidableEq L]
    {X : Scheme.{0}} [IsIntegral X] {q l : ℕ}
    (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (enum : Fin q ≃ I) (d : Fin l ≃ live g) (j₀ : live g)
    (P : Fin q → List (Formula L (Fin q))) (all : allPatchRelations π g enum P)
    (ok : ∀ i : live g, ValidJacobianInput (P (enum.symm i.val)))

include all in
theorem table_test_correct :
    letI := baseField π
    ∀ p, erasedTest (P (enum.symm j₀.val)) (ok j₀) p = true ↔
      chartExpression (fun k => genericRatios g j₀ (enum k)) p = 0 := by
  let := baseField π
  exact idealTest_zero _ _ ((affine_relations π g enum j₀ _).mpr
    (allPatchRelations.liveOnly π g enum P all j₀)) _ (erasedTest_correct _ (ok j₀))

theorem table_pivot_correct :
    letI := baseField π
    ∀ i, representsFraction (K := L) (fun k => genericRatios g j₀ (enum k))
      (pivotUnitCode (enum.symm (has_live g).some.val) (fun k => enum.symm (d k).val) i)
      (pivots g (d i) : X.functionField) := by
  let := baseField π
  exact fun i => pivotUnitCode_correct g enum j₀ d i

theorem table_germ_correct (r : live g → ℕ)
    (cut : ∀ i, Fin (r i) → Formula L (Fin q)) :
    letI := baseField π
    letI : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
      fun i => (baseRing π (projectiveOpen g i)).toAlgebra
    letI : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
    let s := fun i u => chartExpression (fun j => allRatio g (enum j) i) (cut i u)
    ∀ j : Σ i, Fin (r i), representsFraction (fun k => genericRatios g j₀ (enum k))
      (liveCutCode (enum.symm j.1.val) (cut j.1 j.2))
      (X.germToFunctionField _ (s j.1 j.2)) := by
  let := baseField π
  let : ∀ i : live g, Algebra L Γ(X,projectiveOpen g i) :=
    fun i => (baseRing π (projectiveOpen g i)).toAlgebra
  let : ∀ j : live g, Nonempty (projectiveOpen g j) := fun j => j.property
  intro s j
  exact liveCutCode_rep π g enum j₀ j.1 (s j.1 j.2) (cut j.1 j.2) rfl _ rfl
end Q473Plus.Effect.Payload
