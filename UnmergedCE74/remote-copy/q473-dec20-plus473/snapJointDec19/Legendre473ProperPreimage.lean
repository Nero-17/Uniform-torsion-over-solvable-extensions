import Legendre473ProperSquare
import Legendre473GlueScheme
import Legendre473ProperMap

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem projection_overlap_lift (b : Bool) (z : Spec (CommRingCat.of (Chart b)))
    (hz : chartProjection b z ∈ PrimeSpectrum.basicOpen (X : ℚ[X])) :
    z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap (Chart b) (Overlap b)))) := by
  change z ∈ Set.range (PrimeSpectrum.comap (algebraMap (Chart b) (Overlap b)))
  rw [PrimeSpectrum.localization_away_comap_range (Overlap b) (x b)]
  change (aeval (x b) : ℚ[X] →ₐ[ℚ] Chart b) X ∉
    (z : PrimeSpectrum (Chart b)).asIdeal at hz
  rw [aeval_X] at hz
  exact hz

theorem legendre_projection_range {P : Scheme.{0}} (π : legendreScheme ⟶ P)
    (i : Bool → (Spec (CommRingCat.of ℚ[X]) ⟶ P))
    (comm : ∀ b, legendreIn b ≫ π = chartProjection b ≫ i b)
    (inter : ∀ b (z : Spec (CommRingCat.of ℚ[X])), i b z ∈ Set.range (i (!b)) →
      z ∈ PrimeSpectrum.basicOpen (X : ℚ[X])) (b : Bool) :
    π ⁻¹' Set.range (i b) = Set.range (legendreIn b) := by
  apply Set.Subset.antisymm
  · intro z hz
    change π z ∈ Set.range (i b) at hz
    cases b
    · rcases legendre_jointly_surjective z with h | ⟨w, rfl⟩
      · exact h
      change π (legendreIn true w) ∈ _ at hz
      rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply] at hz
      obtain ⟨v, hv⟩ := projection_overlap_lift true w (inter true _ hz)
      let e := Spec.map (overlapEquiv false).toRingEquiv.toCommRingCatIso.hom
      refine ⟨glueLeft (inv e v), ?_⟩
      change legendreInl (glueLeft (inv e v)) = legendreInr w
      rw [← Scheme.Hom.comp_apply, legendre_glue, Scheme.Hom.comp_apply]
      apply congrArg legendreInr
      change (e ≫ Spec.map (CommRingCat.ofHom (algebraMap (Chart true) (Overlap true)))) (inv e v) = w
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
      exact hv
    · rcases legendre_jointly_surjective z with ⟨w, rfl⟩ | h
      · change π (legendreIn false w) ∈ _ at hz
        rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply] at hz
        obtain ⟨v, hv⟩ := projection_overlap_lift false w (inter false _ hz)
        refine ⟨glueRight v, ?_⟩
        change legendreInr (glueRight v) = legendreInl w
        rw [← Scheme.Hom.comp_apply, ← legendre_glue, Scheme.Hom.comp_apply]
        exact congrArg legendreInl hv
      · exact h
  · rintro _ ⟨w, rfl⟩
    exact ⟨chartProjection b w, by rw [← Scheme.Hom.comp_apply, ← comm,
      Scheme.Hom.comp_apply]⟩

theorem legendre_projection_square {P : Scheme.{0}} (π : legendreScheme ⟶ P)
    (i : Bool → (Spec (CommRingCat.of ℚ[X]) ⟶ P)) [∀ b, IsOpenImmersion (i b)]
    (comm : ∀ b, legendreIn b ≫ π = chartProjection b ≫ i b)
    (inter : ∀ b (z : Spec (CommRingCat.of ℚ[X])), i b z ∈ Set.range (i (!b)) →
      z ∈ PrimeSpectrum.basicOpen (X : ℚ[X])) (b : Bool) :
    IsPullback (legendreIn b) (chartProjection b) π (i b) := by
  apply chart_square_of_range _ _ _ _ (comm b)
  intro z hz
  rw [← legendre_projection_range π i comm inter b]
  exact hz

end Q473.Legendre473
