import Q473Plus.Effect.RestrictedGeneric
import Q473Plus.Effect.RestrictedBasis
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  (π : X ⟶ Spec (CommRingCat.of K)) {V W : X.Opens} [Nonempty V] [Nonempty W]
  (av : IsAffineOpen V) (aw : IsAffineOpen W) (g : W ≤ V) {n : ℕ}
include av aw g in
theorem affine_partial :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π W).toAlgebra
    letI := affine_base_tower π (V := V)
    letI := affine_base_tower π (V := W)
    letI := functionField_isFractionRing_of_isAffineOpen X _ av
    letI := functionField_isFractionRing_of_isAffineOpen X _ aw
    ∀ (b : Basis (Fin n) Γ(X,V) (KaehlerDifferential K Γ(X,V)))
      (x : Fin n → Γ(X,V)), (∀ k, b k = D K Γ(X,V) (x k)) →
    ∀ (i : Fin n) (y : Γ(X,W)), ∃ z : Γ(X,W), X.germToFunctionField W z =
      (overlapBasis X.functionField (nonZeroDivisors Γ(X,V)) b).repr
        (D K X.functionField (X.germToFunctionField W y)) i := by
  let _ := baseField π
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π W).toAlgebra
  have := affine_base_tower π (V := V)
  have := affine_base_tower π (V := W)
  have := functionField_isFractionRing_of_isAffineOpen X _ av
  have := functionField_isFractionRing_of_isAffineOpen X _ aw
  intro b x h i y
  obtain ⟨c,hc⟩ := restricted_basis π av aw g b x h
  rw [← restricted_generic_basis π av aw g b x h c hc]
  refine ⟨c.repr (D K Γ(X,W) y) i, ?_⟩
  change algebraMap Γ(X,W) X.functionField _ = (overlapBasis X.functionField
    (nonZeroDivisors Γ(X,W)) c).repr (D K X.functionField (algebraMap Γ(X,W) X.functionField y)) i
  rw [← map_D K K Γ(X,W) X.functionField]
  exact (c.ofIsLocalizedModule_repr_apply X.functionField (nonZeroDivisors Γ(X,W))
    (KaehlerDifferential.map K K Γ(X,W) X.functionField) _ i).symm
end
end Q473Plus.Effect.Payload
