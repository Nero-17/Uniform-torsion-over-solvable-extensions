import Legendre473ProperBoth

noncomputable section
namespace Q473.Legendre473
open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open Q473Plus.Effect.RankTables
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local notation "G" => homogeneousSubmodule (Fin 2) ℚ

def legendreLineIn : Bool → (Spec (CommRingCat.of (Polynomial ℚ)) ⟶ Proj G)
  | false => Spec.map (CommRingCat.ofHom legendre473_chart_equiv.toRingHom) ≫
      Proj.awayι G (X 1) (show X 1 ∈ G 1 from isHomogeneous_X _ _) (by decide)
  | true => Spec.map (CommRingCat.ofHom legendre473_chart_zero_equiv.toRingHom) ≫
      Proj.awayι G (X 0) (show X 0 ∈ G 1 from isHomogeneous_X _ _) (by decide)

instance (b : Bool) : IsOpenImmersion (legendreLineIn b) := by
  cases b
  · change IsOpenImmersion (Spec.map legendre473_chart_equiv.toCommRingCatIso.hom ≫
      Proj.awayι G (X 1) (show X 1 ∈ G 1 from isHomogeneous_X _ _) (by decide))
    infer_instance
  · change IsOpenImmersion (Spec.map legendre473_chart_zero_equiv.toCommRingCatIso.hom ≫
      Proj.awayι G (X 0) (show X 0 ∈ G 1 from isHomogeneous_X _ _) (by decide))
    infer_instance

private theorem intersection_aux {f g : MvPolynomial (Fin 2) ℚ}
    (hf : f ∈ G 1) (hg : g ∈ G 1)
    (e : Away G f ≃+* Polynomial ℚ) (d : Away G g ≃+* Polynomial ℚ)
    (he : e (Away.isLocalizationElem hf hg) = Polynomial.X)
    (z w : Spec (CommRingCat.of (Polynomial ℚ)))
    (h : (Spec.map (CommRingCat.ofHom d.toRingHom) ≫ Proj.awayι G g hg (by decide)) w =
      (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Proj.awayι G f hf (by decide)) z) :
    z ∈ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) := by
  have hmem : (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Proj.awayι G f hf (by decide)) z ∈ Proj.basicOpen G g := by
    rw [← h, ← Proj.opensRange_awayι G g hg (by decide)]
    exact ⟨Spec.map (CommRingCat.ofHom d.toRingHom) w, rfl⟩
  have hz : Spec.map (CommRingCat.ofHom e.toRingHom) z ∈
      Proj.awayι G f hf (by decide) ⁻¹ᵁ Proj.basicOpen G g := hmem
  rw [Proj.awayι_preimage_basicOpen (𝒜 := G) hf (by decide) hg (by decide)] at hz
  change e (Away.isLocalizationElem hf hg) ∉ (z : PrimeSpectrum (Polynomial ℚ)).asIdeal at hz
  change Polynomial.X ∉ (z : PrimeSpectrum (Polynomial ℚ)).asIdeal
  rw [he] at hz
  exact hz

theorem legendreLineIn_inter (b : Bool) (z : Spec (CommRingCat.of (Polynomial ℚ)))
    (hz : legendreLineIn b z ∈ Set.range (legendreLineIn (!b))) :
    z ∈ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) := by
  obtain ⟨w, hw⟩ := hz
  cases b
  · exact intersection_aux (show X 1 ∈ G 1 from isHomogeneous_X _ _)
      (show X 0 ∈ G 1 from isHomogeneous_X _ _) legendre473_chart_equiv legendre473_chart_zero_equiv
      legendre473_chart_one_localization_X z w hw
  · exact intersection_aux (show X 0 ∈ G 1 from isHomogeneous_X _ _)
      (show X 1 ∈ G 1 from isHomogeneous_X _ _) legendre473_chart_zero_equiv legendre473_chart_equiv
      legendre473_chart_zero_localization_X z w hw

end Q473.Legendre473

