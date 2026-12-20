import AtlasSection26Denom
import AtlasSection25PivotRaw
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Module Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {b c r p : ℕ}
theorem section_pivot26 (H : Fin b → List (Formula ℂ (Fin b))) [IsIntegral (equationTarget H)]
    (idx : Fin r → live (equationCoordinates H))
    (W : Fin r → (equationTarget H).Opens) [∀ j, Nonempty (W j)] (i : Fin r) (av : IsAffineOpen (W i))
    (x : ∀ j, Fin p → Γ(equationTarget H,W j)) (z : Fin c → ℂ)
    (full : letI := (baseRing (equationBase H) (W i)).toAlgebra; Algebra.adjoin ℂ (Set.range (x i)) = ⊤) :
    letI := (baseRing (equationBase H) (W i)).toAlgebra
    ∃ (d : ℕ) (u : Fin d → ℂ) (A : Fin r → Fin p → Formula K (Fin p ⊕ Fin (c+d)))
      (B U V : Fin r → Formula K (Fin p ⊕ Fin (c+d))),
      let y := Fin.append z u
      let a := fun q : Formula K (Fin p ⊕ Fin (c+d)) => algebraMap Γ(equationTarget H,W i) (equationTarget H).functionField
        (chartExpression (x i) (specializeGraphParameter y q))
      (∀ q : Formula K (Fin p ⊕ Fin c), specializeGraphParameter y
        (q.relabel (Sum.map id (Fin.castAdd d))) = specializeGraphParameter z q) ∧
      (∀ j, a (B j) ≠ 0) ∧
      (∀ j l, algebraMap Γ(equationTarget H,W j) (equationTarget H).functionField (x j l) * a (B j) = a (A j l)) ∧
      (∀ j, a (V j) ≠ 0) ∧
      (∀ j, (pivots (equationCoordinates H) (idx j) : (equationTarget H).functionField) * a (V j) = a (U j)) ∧
      (∀ j k, B j = V k) := by
  letI := (baseRing (equationBase H) (W i)).toAlgebra
  letI : IsFractionRing Γ(equationTarget H,W i) (equationTarget H).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ _ av
  exact fractionDenom26 K (x i) full z
    (fun j l => algebraMap Γ(equationTarget H,W j) (equationTarget H).functionField (x j l))
    (fun j => (pivots (equationCoordinates H) (idx j) : (equationTarget H).functionField))
#print axioms section_pivot26
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
