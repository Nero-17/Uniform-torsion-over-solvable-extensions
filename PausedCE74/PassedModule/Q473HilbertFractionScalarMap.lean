import Q473HilbertAffineCoordinateRank
namespace Q473Plus.Effect.Payload
variable {K A E : Type} [Field K] [CommRing A] [Field E]
    [Algebra K A] [Algebra A E] [Algebra K E]

theorem hilbertScalarTower473
    (h : ∀ k : K, algebraMap K E k = algebraMap A E (algebraMap K A k)) :
    IsScalarTower K A E := by
  refine ⟨?_⟩
  intro k a e
  simp only [Algebra.smul_def, map_mul, h k, mul_assoc]

end Q473Plus.Effect.Payload
