import Q473StrataClosureF


namespace Q473Plus.Effect.FiniteProof.Lift19
open Polynomial
variable (R : Type) [CommRing R] [IsDomain R] {K L : Type}
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]

theorem primitiveOpenPolynomial21 (z : algebraicClosure K L) :
    ∃ d : R, d ≠ 0 ∧ ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra A K]
      [IsScalarTower R A K], 
      IsUnit (algebraMap R A d) →
      ∃ P : Polynomial A, P.Monic ∧ P.map (algebraMap A K) = minpoly K z ∧
        P.natDegree = (minpoly K z).natDegree ∧
        ∀ (Ω : Type) [Field Ω] (φ : A →+* Ω), (P.map φ).Monic ∧
          (P.map φ).natDegree = (minpoly K z).natDegree := by
  classical
  obtain ⟨d,a,hd,_,_,coeff,_⟩ := primitiveCoefficientData21 R z
  refine ⟨d,hd,?_⟩
  intro A _ _ _ _ unit
  obtain ⟨u,hu⟩ := unit
  have lifts : minpoly K z ∈ Polynomial.lifts (algebraMap A K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    refine ⟨(↑(u⁻¹) : A) * algebraMap R A (a i), ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply R A K, coeff, ← mul_assoc]
    have h : algebraMap A K (↑(u⁻¹) : A) * algebraMap R K d = 1 := by
      rw [IsScalarTower.algebraMap_apply R A K, ← hu, ← map_mul]
      simp
    rw [h, one_mul]
  obtain ⟨P,eq,_,hm⟩ := Polynomial.lifts_and_degree_eq_and_monic lifts
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) z))
  have deg : P.natDegree = (minpoly K z).natDegree := by
    rw [← eq, hm.natDegree_map]
  refine ⟨P,hm,eq,deg,?_⟩
  intro Ω _ φ
  exact ⟨hm.map φ, (hm.natDegree_map φ).trans deg⟩

#print axioms primitiveOpenPolynomial21
end Q473Plus.Effect.FiniteProof.Lift19

