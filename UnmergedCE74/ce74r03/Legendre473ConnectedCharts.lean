import Legendre473ConnectedDomain
import Legendre473ConnectedTensor

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

theorem chart_tensor_domain (K : Type) [Field K] [CharZero K] (b : Bool) :
    IsDomain (K ⊗[ℚ] Chart b) := by
  have hp := equation_map_prime K b
  letI : (Ideal.span {MvPolynomial.map (algebraMap ℚ K) (equation b)}).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let e := chartTensorEquiv K b
  exact Function.Injective.isDomain e.toRingHom e.injective

set_option backward.isDefEq.respectTransparency false in
theorem chart_geometricallyIntegral (b : Bool) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro K _ a Y fst snd h
  letI : CharZero K := ⟨fun m n h ↦ by
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ K).injective
    simpa only [map_natCast] using h⟩
  letI : IsDomain (K ⊗[ℚ] Chart b) := by
    have all : ∀ a' : Algebra ℚ K, letI := a'; IsDomain (K ⊗[ℚ] Chart b) := by
      intro a'
      have ha : a' = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
      rw [ha]
      exact chart_tensor_domain K b
    exact all a
  exact AlgebraicGeometry.IsIntegral.of_isIso
    ((pullbackSpecIso ℚ K (Chart b)).inv ≫ h.flip.isoPullback.inv)

theorem chart_geometricallyConnected (b : Bool) :
    GeometricallyConnected (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))) := by
  refine ⟨fun K _ y Y fst snd h ↦ ?_⟩
  letI : GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))) := chart_geometricallyIntegral b
  letI : IsIntegral Y := GeometricallyIntegral.geometrically_isIntegral (f := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Chart b)))) y fst snd h
  infer_instance

end Q473.Legendre473


