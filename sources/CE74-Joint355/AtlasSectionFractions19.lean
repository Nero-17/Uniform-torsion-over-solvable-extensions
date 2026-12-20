import AtlasSectionChartData
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

theorem chartFractions19 {L : Type} [Field L] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of L)) {n r : ℕ}
    (U : Fin r → X.Opens) [ne : ∀ j, Nonempty (U j)]
    (x : ∀ j, Fin n → imageRing π (U j))
    (num den inv : Fin r → Formula L (Fin n))
    (unit : ∀ j, chartExpression (x j) (den j) * chartExpression (x j) (inv j) = 1) :
    letI := baseField π
    ∃ a : ∀ j, imageRing π (U j), ∀ j,
      let y := fun k => (x j k : X.functionField)
      chartExpression y (den j) ≠ 0 ∧
      chartExpression y (inv j) = (chartExpression y (den j))⁻¹ ∧
      (a j : X.functionField) * chartExpression y (den j) = chartExpression y (num j) ∧
      (a j : X.functionField) = chartExpression y (num j) / chartExpression y (den j) := by
  letI := baseField π
  have ev (j : Fin r) (v : Formula L (Fin n)) :
      ((chartExpression (x j) v : imageRing π (U j)) : X.functionField) =
        chartExpression (fun k => (x j k : X.functionField)) v := by
    induction v with
    | coeff => rfl
    | var => rfl
    | add u v hu hv => exact congrArg₂ (· + ·) hu hv
    | sub u v hu hv => exact congrArg₂ (· - ·) hu hv
    | mul u v hu hv => exact congrArg₂ (· * ·) hu hv
  refine ⟨fun j => chartExpression (x j) (num j) * chartExpression (x j) (inv j), ?_⟩
  intro j
  let y := fun k => (x j k : X.functionField)
  have h : chartExpression y (den j) * chartExpression y (inv j) = 1 := by
    unfold y
    rw [← ev, ← ev]
    exact congrArg (fun z : imageRing π (U j) => (z : X.functionField)) (unit j)
  have hn : chartExpression y (den j) ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hi : chartExpression y (inv j) = (chartExpression y (den j))⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [h, mul_inv_cancel₀ hn]
  refine ⟨hn, hi, ?_, ?_⟩
  · change ((chartExpression (x j) (num j) : imageRing π (U j)) : X.functionField) *
      ((chartExpression (x j) (inv j) : imageRing π (U j)) : X.functionField) *
      chartExpression y (den j) = chartExpression y (num j)
    rw [ev, ev, mul_assoc, mul_comm (chartExpression y (inv j)), h, mul_one]
  · change ((chartExpression (x j) (num j) : imageRing π (U j)) : X.functionField) *
      ((chartExpression (x j) (inv j) : imageRing π (U j)) : X.functionField) =
      chartExpression y (num j) / chartExpression y (den j)
    rw [ev, ev, hi, div_eq_mul_inv]
#print axioms chartFractions19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
