import Q473Plus.Effect.CommonChart
import Q473Plus.Effect.PrimitiveHypersurface
import Q473Plus.Effect.ReverseHypersurface
namespace Q473Plus.Effect.RelativeConstants
open scoped TensorProduct
set_option maxHeartbeats 1200000
theorem common_equation (k ι Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    {S : Type} [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Module.IsTorsionFree (MvPolynomial ι k) S] [IsDomain (S ⊗[k] Ω)]
    (s : S) (hs : IsIntegral (MvPolynomial ι k) s) :
    ∃ F : MvPolynomial (Option ι) k,
      F = (MvPolynomial.optionEquivLeft k ι).symm (minpoly (MvPolynomial ι k) s) ∧
      Irreducible (MvPolynomial.map (algebraMap k Ω) F) ∧
      Nonempty ((MvPolynomial (Option ι) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin (MvPolynomial ι k) {s}) := by
  obtain ⟨F,hF,⟨e⟩⟩ := primitive_hypersurface k ι s hs
  refine ⟨F,hF,?_,⟨e⟩⟩
  let f := ((Algebra.adjoin (MvPolynomial ι k) {s}).val.restrictScalars k).comp e.toAlgHom
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let g := AlgHom.id k Ω
  let j := Algebra.TensorProduct.map f g
  have hj : Function.Injective j := TensorProduct.map_injective_of_flat_flat
    f.toLinearMap g.toLinearMap hf (Function.injective_id)
  letI := Function.Injective.isDomain j hj
  apply Atlas.Query.irreducible_of_tensor_domain F
  rw [hF]
  exact (map_ne_zero_iff _ (MvPolynomial.optionEquivLeft k ι).symm.injective).mpr
    (minpoly.ne_zero hs)
open IntermediateField
theorem generic_chart (k ι Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    {S K L : Type} [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Module.IsTorsionFree (MvPolynomial ι k) S] [IsDomain (S ⊗[k] Ω)]
    [Module.Finite (MvPolynomial ι k) S] [Field K] [Field L]
    [Algebra (MvPolynomial ι k) K] [IsFractionRing (MvPolynomial ι k) K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] [FiniteDimensional K L] [CharZero K]
    (comm : (algebraMap S L).comp (algebraMap (MvPolynomial ι k) S) =
      (algebraMap K L).comp (algebraMap (MvPolynomial ι k) K)) :
    ∃ (s : S) (a : MvPolynomial ι k) (F : MvPolynomial (Option ι) k),
      a ≠ 0 ∧ K⟮algebraMap S L s⟯ = ⊤ ∧
      F = (MvPolynomial.optionEquivLeft k ι).symm (minpoly (MvPolynomial ι k) s) ∧
      Irreducible (MvPolynomial.map (algebraMap k Ω) F) ∧
      Nonempty ((MvPolynomial (Option ι) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin (MvPolynomial ι k) {s}) ∧
      Nonempty (Localization.Away (algebraMap (MvPolynomial ι k)
          (Algebra.adjoin (MvPolynomial ι k) {s}) a) ≃ₐ[MvPolynomial ι k]
        Localization.Away (algebraMap (MvPolynomial ι k) S a)) := by
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K L
  obtain ⟨s,a,ha,hs,e⟩ := primitive_chart comm z hz
  obtain ⟨F,hF,hi,u⟩ := common_equation k ι Ω s (Algebra.IsIntegral.isIntegral s)
  exact ⟨s,a,F,ha,hs,hF,hi,u,e⟩
#print axioms common_equation
#print axioms generic_chart
end Q473Plus.Effect.RelativeConstants
