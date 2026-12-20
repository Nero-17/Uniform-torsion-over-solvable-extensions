import AtlasSectionFractions19
import Q473Plus.Effect.PatchRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

theorem chartFractionIdeal19 {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) {n r : ℕ}
    (U : Fin r → X.Opens) [ne : ∀ j, Nonempty (U j)]
    (x : ∀ j, Fin n → imageRing π (U j))
    (E : Fin r → List (Formula L (Fin n)))
    (rel : ∀ j, relations (x j) (E j))
    (num den inv : Fin r → Formula L (Fin n))
    (cert : ∀ j, (den j).poly id * (inv j).poly id - 1 ∈
      Ideal.span ((fun v : Formula L (Fin n) => v.poly id) '' {v | v ∈ E j})) :
    letI := baseField π
    ∃ a : ∀ j, imageRing π (U j), ∀ j,
      let y := fun k => (x j k : X.functionField)
      chartExpression y (den j) ≠ 0 ∧
      chartExpression y (inv j) = (chartExpression y (den j))⁻¹ ∧
      (a j : X.functionField) * chartExpression y (den j) = chartExpression y (num j) ∧
      (a j : X.functionField) = chartExpression y (num j) / chartExpression y (den j) := by
  apply chartFractions19 π U x num den inv
  intro j
  have h := cert j
  have e := rel j
  unfold relations at e
  rw [← e] at h
  have hz := RingHom.mem_ker.mp h
  change aeval (x j) ((den j).poly id * (inv j).poly id - 1) =
    (0 : imageRing π (U j)) at hz
  simpa only [map_sub, map_mul, map_one, expression_aeval, sub_eq_zero] using hz
#print axioms chartFractionIdeal19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
