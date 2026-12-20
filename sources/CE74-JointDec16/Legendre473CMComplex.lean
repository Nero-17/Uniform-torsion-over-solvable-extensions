import Q473.Variety.ComplexAction

open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge

namespace Q473Plus.Lie

theorem legendre473_cm_complex {K : Type} [Field K] {A : AbelianVariety K}
    (ι : AlgebraicClosure K →+* ℂ)
    (h : ∃ a : AddMonoid.End A.Points, a ∈ geometricEndRing A ∧
      ∀ m : ℤ, a ≠ m • (1 : AddMonoid.End A.Points)) :
    ∃ F : GeometricEndFamily A, ∀ m : ℤ, ∃ x : A.ComplexPoints ι,
      F.complex ι x ≠ m • x := by
  obtain ⟨a, ⟨F, hF⟩, ha⟩ := h
  refine ⟨F, fun m => ?_⟩
  by_contra! hall
  apply ha m
  apply AddMonoidHom.ext
  intro x
  apply A.toComplex_injective ι
  change A.toComplex ι (a x) = A.toComplex ι (m • x)
  rw [← hF, ← F.complex_toComplex, hall, map_zsmul]

end Q473Plus.Lie
