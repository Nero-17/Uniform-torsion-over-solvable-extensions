import SearchLift21Scaled

namespace Q473Plus.Effect.FiniteProof.Lift19
open IntermediateField

-- The integral generator used for the graph also supplies its degree bound.
theorem integralConstants943 (R K L : Type) [CommRing R] [IsDomain R]
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [CharZero K] [Algebra.EssFiniteType K L] :
    ∃ z : algebraicClosure K L, K⟮z⟯ = ⊤ ∧ IsIntegral R z.val ∧
      FiniteDimensional K (algebraicClosure K L) ∧
      (minpoly K z).natDegree = Module.finrank K (algebraicClosure K L) ∧
      ∀ E : IntermediateField K (algebraicClosure K L),
        Module.finrank K E ≤ (minpoly K z).natDegree := by
  obtain ⟨z, hz, hi⟩ := scaled21 (R := R) (K := K) (L := L)
  have integral : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  letI : FiniteDimensional K ↥(⊤ : IntermediateField K (algebraicClosure K L)) := by
    rw [← hz]
    exact IntermediateField.adjoin.finiteDimensional integral
  letI : FiniteDimensional K (algebraicClosure K L) :=
    Module.Finite.of_surjective
      (⊤ : IntermediateField K (algebraicClosure K L)).val.toLinearMap
      (fun x => ⟨⟨x, by simp⟩, rfl⟩)
  have degree := IntermediateField.adjoin.finrank integral
  rw [hz] at degree
  have topDegree : Module.finrank K ↥(⊤ : IntermediateField K (algebraicClosure K L)) =
      Module.finrank K (algebraicClosure K L) :=
    (LinearEquiv.ofBijective
      (⊤ : IntermediateField K (algebraicClosure K L)).val.toLinearMap
      ⟨(⊤ : IntermediateField K (algebraicClosure K L)).val.injective,
        fun x => ⟨⟨x, by simp⟩, rfl⟩⟩).finrank_eq
  rw [topDegree] at degree
  refine ⟨z, hz, hi, inferInstance, degree.symm, fun E => ?_⟩
  rw [← degree]
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective E.val.toLinearMap from E.val.injective)

end Q473Plus.Effect.FiniteProof.Lift19
