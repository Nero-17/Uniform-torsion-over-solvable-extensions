import Q473Plus.Effect.AffineDimension
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
theorem affine_finite_generators {K : Type} [Field K] {X : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π] (U : X.Opens) (av : IsAffineOpen U) :
    letI := (baseRing π U).toAlgebra
    ∃ (n : ℕ) (x : Fin n → Γ(X,U)), Algebra.adjoin K (Set.range x) = ⊤ := by
  let _ := (baseRing π U).toAlgebra
  have ft : Algebra.FiniteType K Γ(X,U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) av le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  obtain ⟨s,hs⟩ := ft.out
  refine ⟨s.card,Subtype.val ∘ (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm,?_⟩
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]
  exact hs
end Q473Plus.Effect.Payload

