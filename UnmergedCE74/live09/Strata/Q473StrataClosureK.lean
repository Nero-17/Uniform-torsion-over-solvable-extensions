import Q473StrataReviewI

namespace Q473Plus.Effect.FiniteProof.Lift19

variable (R : Type) [CommRing R] [IsDomain R] {K L : Type}
  [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]

/-- Intersect the coefficient open with an existing nonempty principal open.
Every point of the resulting open induces an evaluation of the same
localized monic polynomial. -/
theorem primitiveIntersectOpen21 (z : algebraicClosure K L) (c : R) (hc : c ≠ 0) :
    ∃ d : R, c * d ≠ 0 ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra A K] [IsScalarTower R A K]
        [IsLocalization.Away (c * d) A],
        ∃ p : Polynomial A, p.Monic ∧ p.map (algebraMap A K) = minpoly K z ∧
          ∀ (Ω : Type) [Field Ω] (φ : R →+* Ω), φ (c * d) ≠ 0 →
            ∃ ψ : A →+* Ω, (∀ r, ψ (algebraMap R A r) = φ r) ∧
              φ c ≠ 0 ∧ φ d ≠ 0 ∧ (p.map ψ).Monic ∧
              (p.map ψ).natDegree = (minpoly K z).natDegree := by
  obtain ⟨d,hd,spread⟩ := primitiveOpenPolynomial21 R z
  refine ⟨d,mul_ne_zero hc hd,?_⟩
  intro A _ _ _ _ _
  have hu : IsUnit (algebraMap R A (c * d)) :=
    IsLocalization.Away.algebraMap_isUnit (c * d)
  rw [map_mul] at hu
  obtain ⟨p,hm,heq,_,hs⟩ := spread A (isUnit_of_mul_isUnit_right hu)
  refine ⟨p,hm,heq,?_⟩
  intro Ω _ φ hφ
  have hunit : IsUnit (φ (c * d)) := isUnit_iff_ne_zero.mpr hφ
  let ψ : A →+* Ω := IsLocalization.Away.lift (c * d) hunit
  rw [map_mul] at hφ
  refine ⟨ψ,?_,left_ne_zero_of_mul hφ,right_ne_zero_of_mul hφ,hs Ω ψ⟩
  intro r
  exact IsLocalization.Away.lift_eq (c * d) hunit r

end Q473Plus.Effect.FiniteProof.Lift19
