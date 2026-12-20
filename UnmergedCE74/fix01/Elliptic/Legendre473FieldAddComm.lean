import Legendre473Variety

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety
namespace Q473.Legendre473

set_option backward.isDefEq.respectTransparency false in
theorem legendre_add_comm_of_field_add
    (proper : IsProper legendreToBase)
    (reduced : GeometricallyReduced legendreToBase)
    (o : Law.Operations legendreObject)
    (h : ∀ (L : Type) [Field L] (s : Spec (.of L) ⟶ Spec (.of ℚ)),
      ∃ (G : Type) (inst : AddCommGroup G) (f : (Over.mk s ⟶ legendreObject) → G),
        letI := inst
        Function.Injective f ∧ ∀ x y, f (o.add x y) = f x + f y)
    {T : Over (Spec (.of ℚ))} (x y : T ⟶ legendreObject) :
    o.add x y = o.add y x := by
  letI : IsProper legendreObject.hom := proper
  letI : GeometricallyReduced legendreObject.hom := reduced
  letI : Smooth legendreObject.hom := legendreToBase_smooth
  letI := Law.triple_reduced legendreObject
  let p : legendreObject ⨯ (legendreObject ⨯ legendreObject) ⟶ legendreObject := prod.fst
  let q : legendreObject ⨯ (legendreObject ⨯ legendreObject) ⟶ legendreObject :=
    prod.snd ≫ prod.fst
  have hc : o.add p q = o.add q p := by
    apply Law.ext_reduced _ _
    intro L i s u
    obtain ⟨G, inst, f, hf, ha⟩ := h L s
    letI : AddCommGroup G := inst
    rw [o.add_nat, o.add_nat]
    apply hf
    rw [ha, ha, add_comm]
  simpa only [o.add_nat, p, q, prod.lift_fst, prod.lift_snd_assoc, prod.lift_snd]
    using congrArg (fun g => prod.lift x (prod.lift y y) ≫ g) hc

end Q473.Legendre473
