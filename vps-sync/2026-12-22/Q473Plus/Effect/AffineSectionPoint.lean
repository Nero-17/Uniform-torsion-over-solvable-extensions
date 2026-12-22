import Q473Plus.Effect.RechartBase
import Q473Plus.Effect.AffineValue
import Q473Plus.Effect.FieldPoints
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem affine_section_point {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) {U : X.Opens}
    (hu : IsAffineOpen U) :
    letI := (baseRing π U).toAlgebra
    ∀ f : Γ(X,U) →ₐ[K] Ω, ∃ y : Spec (CommRingCat.of Ω) ⟶ X,
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
      ∃ h : ⊤ ≤ y ⁻¹ᵁ U, ∀ r : Γ(X,U),
        (Scheme.ΓSpecIso (.of Ω)).hom (y.appLE U ⊤ h r) = f r := by
  let _ := (baseRing π U).toAlgebra
  intro f
  let j := rechart hu (RingEquiv.refl _)
  have hj : ⊤ ≤ j ⁻¹ᵁ U := by
    exact (j.preimage_image_eq ⊤).ge.trans ((TopologicalSpace.Opens.map j.base).map
      (homOfLE (show j ''ᵁ ⊤ ≤ U from (rechart_range hu (RingEquiv.refl _)).le))).le
  have hb : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U))) :=
    rechart_base hu (RingEquiv.refl _) π (fun _ => rfl)
  refine ⟨chartPoint j f,point_base π j hb f,in_chart j f hj,fun r => ?_⟩
  have he : chartScalar j hj r = r :=
    ConcreteCategory.congr_hom (rechart_app hu (RingEquiv.refl _) hj) _
  exact (affine_value j f hj r).trans (congrArg f he)

end Q473Plus.Effect.Payload
