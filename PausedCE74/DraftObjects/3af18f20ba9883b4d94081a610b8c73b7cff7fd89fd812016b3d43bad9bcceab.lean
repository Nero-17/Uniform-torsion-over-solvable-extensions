import Legendre473BaseCover
import Legendre473BaseLift
import Legendre473BaseOverlap

namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

theorem legendre_field_range {K : Type} [Field K] [Algebra ℚ K]
    (p : Spec (CommRingCat.of K) ⟶ legendreScheme)
    (hp : p ≫ legendreToBase = Spec.map (CommRingCat.ofHom (algebraMap ℚ K))) :
    p = Spec.map (CommRingCat.ofHom (infinityEval K).toRingHom) ≫ legendreInr ∨
      ∃ f : Chart false →ₐ[ℚ] K,
        p = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ legendreInl := by
  obtain ⟨b,g,hg⟩ := legendre_field_factor p
  obtain ⟨f,hf⟩ := chartLift_of_factor (b := b) g (by rw [hg]; exact hp)
  rw [← hg, ← hf]
  cases b with
  | false => exact Or.inr ⟨f,rfl⟩
  | true =>
    by_cases hx : f (x true) = 0
    · rw [infinityEval_unique f hx]
      exact Or.inl rfl
    · exact Or.inr (legendre_inr_to_inl f hx)

end Q473.Legendre473
