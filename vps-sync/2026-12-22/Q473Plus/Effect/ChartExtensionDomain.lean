import Q473Plus.Effect.RechartBase
import Q473Plus.Effect.GeometricRadical
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.Category.Ring.Constructions

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry TensorProduct

set_option maxHeartbeats 1400000 in
theorem chart_extension_domain {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) [GeometricallyIrreducible π]
    [Smooth π] {U : X.Opens} [Nonempty U] (hu : IsAffineOpen U) :
    letI := (baseRing π U).toAlgebra
    IsDomain (Ω ⊗[K] Γ(X,U)) := by
  let _ := (baseRing π U).toAlgebra
  let j := rechart hu (RingEquiv.refl _)
  have hb : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U))) :=
    rechart_base hu (RingEquiv.refl _) π (fun _ => rfl)
  haveI : Surjective (j ≫ π) := by
    obtain ⟨x, hx⟩ := ‹Nonempty U›.some
    rw [← rechart_range hu (RingEquiv.refl _)] at hx
    obtain ⟨y, _, _⟩ := hx
    exact ⟨fun _ => ⟨y, Subsingleton.elim _ _⟩⟩
  haveI : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U)))) := by
    rw [← hb]
    infer_instance
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X,U)))) := by
    rw [← hb]
    infer_instance
  haveI : Algebra.Smooth K Γ(X,U) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  haveI : IsReduced (Ω ⊗[K] Γ(X,U)) := smooth_field_reduced Ω _
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K Ω Γ(X,U)).flip
  apply (affine_isIntegral_iff (CommRingCat.of (Ω ⊗[K] Γ(X,U)))).mp
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ sq, inferInstance⟩

end Q473Plus.Effect.Payload

