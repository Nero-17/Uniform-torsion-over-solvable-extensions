import Q473.Division.ActualInputs
import Q473.Division.WeilModel
import Q473.Division.RangeOrder

/-! # From a genuine polarisation and Weil pairing to the uniform prime bound -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge IntermediateField

namespace Q473.Division

/-- The classical duality input is independent of both the particular CM
image and the torsion prime. -/
def WeilDualityOver (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (H : Subgroup (Field.absoluteGaloisGroup K)),
    IsClosed (H : Set (Field.absoluteGaloisGroup K)) →
    FiniteDimensional K (fixedField H) →
    ∀ Y : AbelianVariety (fixedField H), 0 < Y.dim → Nonempty (PolarisedDuality H Y)

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem imagePairings_of_weil (geo : GeometricInputs A)
    (hweil : WeilDualityOver K) (p : ℕ) [Fact p.Prime] : ImagePairings A geo p := by
  obtain ⟨hc, hi, _⟩ := endomorphismField_index_bound geo.action geo.continuous _
    geo.red geo.red_injective
  have hfield := finiteDimensional_fixedField_of_finiteIndex geo.action.ker hc hi
  intro B f hB hrep hf hS
  obtain ⟨Y, hy, _, j, hj⟩ := geo.descent geo.action.ker hc hfield B f hB hrep hf hS
  obtain ⟨L⟩ := hweil geo.action.ker hc hfield Y (by rw [hy]; exact hB.1.1)
  obtain ⟨ι, ⟨e⟩⟩ := geo.uniformisation B hB
  obtain ⟨n, r, hn, hr, _⟩ := geo.retraction B f hB hrep hf
  have horder : ∀ m : ℕ, ∃ x : Y.sections (fixedGeometricSpec geo.action.ker),
      addOrderOf x = p ^ m := by
    intro m
    obtain ⟨x, hx⟩ := exists_addOrderOf_range_retraction A B hB.1.1 ι e f r n hn hr p m
    exact ⟨j.symm x, (addOrderOf_injective j.symm.toAddMonoidHom j.symm.injective x).trans hx⟩
  exact (polarised_model_pairing geo.action.ker Y p L horder).transport
    (A := A) f.range hS j hj

theorem rasmussen_tamagawa_of_geometric_theorems
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (htorus : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
      ∃ j : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
        Nonempty (B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle)))
    {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (homology : ↥(geometricEndRing A) →+* Module.End ℤ M)
    (hinj : Function.Injective homology) (hdim : Module.finrank ℤ M = 2 * A.dim)
    (hsplit : PoincareSplitting A) (hdesc : StableCMImageModel A)
    (hweil : WeilDualityOver K)
    (p : ℕ) [Fact p.Prime] (hg : 0 < A.dim) (d : ℕ) (hd : Module.finrank ℚ K ≤ d)
    (primeBound lombardo : ℕ → ℕ → ℕ)
    (hprime : NoGeometricCMFactor A → ∀ x : A.Points, x ≠ 0 → p • x = 0 →
      (∃ h, ∀ s ∈ Subgroup.derivedSeries (Field.absoluteGaloisGroup K) h, s • x = x) →
        p ≤ primeBound A.dim d)
    (hl : LombardoFixed K p lombardo) (hp : RasmussenTamagawaCondition A p) :
    p ≤ divisionPrimeBound A.dim d (3 ^ (((2 * A.dim)^2)^2))
      (primeBound A.dim d) lombardo := by
  obtain ⟨geo⟩ := geometricInputs_of_endomorphisms A ι e htorus homology hinj hdim hsplit hdesc
  exact section_seven A geo p hg d hd primeBound lombardo hprime
    (imagePairings_of_weil A geo hweil p) hl hp

end Q473.Division
