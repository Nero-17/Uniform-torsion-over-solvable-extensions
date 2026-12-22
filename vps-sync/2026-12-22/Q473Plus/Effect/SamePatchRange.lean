import Q473Plus.Effect.SamePatchScalar
import Q473Plus.Effect.ClosedRangeIso
import Q473Plus.Effect.GeometricOutside
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K : Type} [Field K] {n : ℕ} {X Y : Scheme.{0}}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective (Fin n))
    (ρ : Y ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ projective (Fin n))
    [IsClosedImmersion (prod.lift ρ f)] (E : Fin n → List (Formula K (Fin n)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem same_patch_range (r : allPatchRelations π g (Equiv.refl _) E)
    (s : allPatchRelations ρ f (Equiv.refl _) E)
    (ext : ∀ {Ω : Type} [Field Ω] (y z : Spec (CommRingCat.of Ω) ⟶ projective (Fin n))
      (i : Fin n) (hy : ⊤ ≤ y ⁻¹ᵁ coordOpen i) (hz : ⊤ ≤ z ⁻¹ᵁ coordOpen i),
      (∀ k, chartScalar y hy (coordRatio k i) = chartScalar z hz (coordRatio k i)) → y = z) :
    Set.range (prod.lift π g) ⊆ Set.range (prod.lift ρ f) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨Ω,fl,alg,y,hy,hx⟩ := point_over π x
  let p := IsLocalRing.closedPoint Ω
  have cov : g x ∈ iSup (coordOpen (I := Fin n)) := by rw [coord_cover]; trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp cov
  have hv : ⊤ ≤ y ⁻¹ᵁ (g ⁻¹ᵁ coordOpen i) := by
    intro q _
    change g (y q) ∈ coordOpen i
    rw [hx]
    exact hi
  obtain ⟨z,hz,hu,val⟩ := same_patch_scalar π g ρ f E r s y hy i hv
  have same : z ≫ prod.lift ρ f = y ≫ prod.lift π g := by
    apply prod.hom_ext
    · simpa only [Category.assoc,prod.lift_fst] using hz
    · simpa only [Category.assoc,prod.lift_snd] using ext (z ≫ f) (y ≫ g) i hu hv val
  refine ⟨z p,?_⟩
  change (z ≫ prod.lift ρ f) p = _
  rw [same]
  change prod.lift π g (y p) = _
  rw [hx]
end Q473Plus.Effect.Payload
