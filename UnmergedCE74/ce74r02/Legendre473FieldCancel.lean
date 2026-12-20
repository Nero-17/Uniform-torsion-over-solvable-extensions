import Legendre473Variety

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry Q473.Variety

/-- The comparison need only check addition and the inverse-pair formula.
The unit comparison follows by cancelling its image in the target group. -/
theorem fieldCheck_of_add_and_inversePair
    (o : Law.Operations legendreObject)
    (test : ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of ℚ)),
      ∃ (G : Type) (inst : AddCommGroup G) (f : (Over.mk s ⟶ legendreObject) → G),
        letI := inst
        Function.Injective f ∧
        (∀ x y : Over.mk s ⟶ legendreObject, f (o.add x y) = f x + f y) ∧
        o.add (o.zero (Over.mk s)) (o.zero (Over.mk s)) = o.zero (Over.mk s) ∧
        ∀ x : Over.mk s ⟶ legendreObject, o.add (o.neg x) x = o.zero (Over.mk s)) :
    Law.FieldCheck o := by
  intro L instL s
  obtain ⟨G, inst, f, hf, ha, hu, hi⟩ := test L s
  letI : AddCommGroup G := inst
  have hz : f (o.zero (Over.mk s)) = 0 := by
    refine add_right_cancel (show f (o.zero (Over.mk s)) + f (o.zero (Over.mk s)) = 0 + f (o.zero (Over.mk s)) from ?_)
    rw [← ha, hu, zero_add]
  refine ⟨G, inst, f, hf, hz, ?_, ha⟩
  intro x
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← ha, hi x, hz]

end Q473.Legendre473

