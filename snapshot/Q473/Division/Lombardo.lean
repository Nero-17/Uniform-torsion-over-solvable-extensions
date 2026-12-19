import Q473.Division.FixedModel

/-! # Descent and the arithmetic input to the CM case -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

/-- Descent of a Galois-stable image, preserving the identification on
geometric points. This input is independent of the prime. -/
def CMImageDescent (A : AbelianVariety K) : Prop :=
  ∀ (H : Subgroup (Field.absoluteGaloisGroup K)), IsClosed (H : Set (Field.absoluteGaloisGroup K)) →
    FiniteDimensional K (fixedField H) →
    ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      (∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range) →
      ∃ Y : AbelianVariety (fixedField H), Y.dim = B.dim ∧ SimpleCMModel H Y ∧
        ∃ j : Y.sections (fixedGeometricSpec H) ≃+ f.range,
          ∀ (s : H) x, (j (Y.restrict (fixedSpecAction H s) x) : A.Points) =
            (s : Field.absoluteGaloisGroup K) • (j x : A.Points)

/-- Lombardo, Math. Res. Lett. 25 (2018), Theorem 1.4, specialised to
geometrically simple CM varieties over intermediate number fields. -/
def LombardoFixed (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (bound : ℕ → ℕ → ℕ) : Prop :=
  ∀ (H : Subgroup (Field.absoluteGaloisGroup K)), IsClosed (H : Set (Field.absoluteGaloisGroup K)) →
    FiniteDimensional K (fixedField H) → ∀ b, Module.finrank ℚ (fixedField H) ≤ b →
    ∀ Y : AbelianVariety (fixedField H), 0 < Y.dim → SimpleCMModel H Y →
      fixedModelKernel H Y p ≤ ((primeCyclotomic K p).comp H.subtype).ker →
      ProPOver.{0,0} p ((primeCyclotomic K p).comp H.subtype).ker (fixedModelKernel H Y p) →
      p ≤ bound b Y.dim

theorem lombardoOnImages_of_descent (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]
    (bound : ℕ → ℕ → ℕ) (hdesc : CMImageDescent A)
    (hCM : LombardoFixed K p bound) : LombardoOnImages A p bound := by
  intro H hc hf b hb B f hB hrep hn hS hroots hpro
  obtain ⟨Y, hy, hsimple, j, hj⟩ := hdesc H hc hf B f hB hrep hn hS
  have hdim : 0 < Y.dim := by rw [hy]; exact hB.1.1
  have heq := fixedModelKernel_eq H Y (A := A) p f.range hS j hj
  rw [← hy]
  apply hCM H hc hf b hb Y hdim hsimple
  · rwa [heq]
  · rwa [heq]

end Q473.Division
