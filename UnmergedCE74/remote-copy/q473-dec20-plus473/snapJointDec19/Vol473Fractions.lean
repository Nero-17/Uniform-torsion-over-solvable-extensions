import Vol473Section

open AlgebraicGeometry Q473Plus.Volume.Cartier

namespace Q473Plus.Cad

theorem vol473_affine_fractions
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    (U : Z.Opens) [Nonempty U] [Algebra ℂ Γ(Z, U)]
    (h : ∀ z : ℂ, Z.germToFunctionField U (algebraMap ℂ Γ(Z, U) z) =
      algebraMap ℂ Z.functionField z)
    (hU : IsAffineOpen U) {D : Type*} (b : D → Z.functionField) :
    ∀ i, ∃ p q : sectionRegularRing Z U h, (q : Z.functionField) ≠ 0 ∧
      b i = (p : Z.functionField) / (q : Z.functionField) := by
  intro i
  letI : IsFractionRing Γ(Z, U) Z.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z U hU
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective Γ(Z, U) (b i)
  have mem (x : Γ(Z, U)) : algebraMap Γ(Z, U) Z.functionField x ∈
      sectionRegularRing Z U h := ⟨x, rfl⟩
  refine ⟨⟨_, mem p⟩, ⟨_, mem q⟩, ?_, hpq.symm⟩
  change algebraMap Γ(Z, U) Z.functionField q ≠ 0
  intro hz
  apply (nonZeroDivisors.ne_zero hq)
  exact IsFractionRing.injective Γ(Z, U) Z.functionField (hz.trans (map_zero _).symm)

end Q473Plus.Cad
