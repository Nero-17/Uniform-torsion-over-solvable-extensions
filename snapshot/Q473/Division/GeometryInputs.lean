import Q473.Division.VarietyBound
import Q473.Variety.Divisibility

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (p : ℕ) [Fact p.Prime] (H : Subgroup (Field.absoluteGaloisGroup K))

/-- Complex uniformisation supplies divisibility. A retraction up to a positive
integer supplies a cleared projector on the geometric image. -/
theorem imageGeometry_of_uniformisation_retraction
    (htorus : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
      ∃ ι : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
        Nonempty (B.ComplexPoints ι ≃+ (Fin (2 * B.dim) → Additive Circle)))
    (hret : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∃ (n : ℕ) (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K))),
        0 < n ∧ (∀ x, r (f x) = n • x) ∧
        ∀ s ∈ H, ∀ x, (f.comp r) (s • x) = s • (f.comp r) x)
    (hdim : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 → B.dim ≤ A.dim)
    (hpair : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∀ hS : ∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range,
        HasPrimeEquivariantPairing H.subtype (rangeLayerAction H f.range hS p) p) :
    ImageGeometry A p H := by
  refine ⟨?_, ?_, hdim, hpair⟩
  · intro B hB n hn
    obtain ⟨ι, ⟨e⟩⟩ := htorus B hB
    exact B.closedBase_divisible_of_uniformisation ι e n hn
  · intro B f hB hrep hf
    obtain ⟨n, r, hn, hr, hequiv⟩ := hret B f hB hrep hf
    refine ⟨n, f.comp r, hn, hequiv, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨r x, rfl⟩
    · intro x
      rw [AddMonoidHom.comp_apply, hr, map_nsmul]

/-- It suffices for the cleared projector to lie in an integral endomorphism
ring whose action on geometric points commutes with the subgroup. -/
theorem imageGeometry_of_integral_retraction
    (htorus : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
      ∃ ι : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
        Nonempty (B.ComplexPoints ι ≃+ (Fin (2 * B.dim) → Additive Circle)))
    {R : Type*} [Ring R] (act : R →+* AddMonoid.End A.Points)
    (hact : ∀ u : R, ∀ s ∈ H, ∀ x : A.Points, act u (s • x) = s • act u x)
    (hret : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∃ (n : ℕ) (r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K))),
        0 < n ∧ (∀ x, r (f x) = n • x) ∧
        ∃ u : R, act u = f.comp r)
    (hdim : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 → B.dim ≤ A.dim)
    (hpair : ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      ∀ hS : ∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range,
        HasPrimeEquivariantPairing H.subtype (rangeLayerAction H f.range hS p) p) :
    ImageGeometry A p H := by
  refine imageGeometry_of_uniformisation_retraction A p H htorus ?_ hdim hpair
  intro B f hB hrep hf
  obtain ⟨n, r, hn, hr, u, hu⟩ := hret B f hB hrep hf
  refine ⟨n, r, hn, hr, ?_⟩
  intro s hs x
  rw [← hu]
  exact hact u s hs x

end Q473.Division
