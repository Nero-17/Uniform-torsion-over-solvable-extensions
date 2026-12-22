import Q473Plus.Effect.GermOverlap
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {R : Type} [CommRing R]
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]

def chartLift : R →+* Γ(X,j ''ᵁ ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (j.appIso ⊤).inv).hom

theorem chartLift_value (a : R) :
    chartScalar j (Scheme.Hom.preimage_image_eq j ⊤).ge (chartLift j a) = a := by
  let f := j.appIso ⊤ ≪≫ Scheme.ΓSpecIso (.of R)
  have h := ConcreteCategory.congr_hom f.inv_hom_id a
  unfold chartScalar
  rw [← j.appIso_hom']
  exact h

theorem chartLift_unit (a : R) (ha : IsUnit a) :
    IsUnit (chartLift j a) := ha.map _
end
end Q473Plus.Effect.Payload
