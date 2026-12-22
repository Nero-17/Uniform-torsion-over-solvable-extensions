import Q473Plus.Effect.CoefficientGeneral
import Q473Plus.Effect.OpenBaseChange
import Q473Plus.Effect.ResidueBaseChange

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open UniformBombieriLang.BirationalTypes
variable {k K J R : Type} [Field R] [Field k] [Field K] [Algebra k K] [CharZero k] [IsAlgClosed k] {d : ℕ}

theorem coefficient_geometric [Finite J] (refs : SchemeReferences)
    (empty : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of k)), emptyLogReference π)
    (schnell : ∀ {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k)), schnellOnModel π)
    (model : ∀ (F : Type) [Field F] [Algebra k F], (⊤ : IntermediateField k F).FG →
      ¬ Algebra.IsAlgebraic k F → projectiveTensorModel k F d)
    (ι : R →+* k) (a : Fin d → k) (E : Set (MvPolynomial J R))
    (gt : ∀ y : algebraPoints (MvPolynomial.map ι '' E) K,
      GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin d → K)
    (ho : MvPolynomial.eval₂ ((algebraMap k K).comp ι) (Sum.elim (algebraMap k K ∘ a) z)
      (separableOpen R J d) ≠ 0)
    (eq : ∀ F ∈ E, ∀ i : Fin d,
      MvPolynomial.eval₂ ((algebraMap k K).comp ι) (Sum.elim (algebraMap k K ∘ a) z)
        ((universalResidue d F).coeff i.val) = 0) :
    GeneralType k (IntermediateField.adjoin k (Set.range z)) := by
  apply coefficient_general refs empty schnell model a _ gt z
  · rw [← open_base_change ι J d, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact ho
  · rintro _ ⟨F,hF,rfl⟩ i
    rw [← universalResidue_baseChange, Polynomial.coeff_map,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact eq F hF i
end Q473Plus.Effect.Degree
