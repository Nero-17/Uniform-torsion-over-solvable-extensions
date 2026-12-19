import Q473.Division.Retraction
import Q473.Division.DescentImage
import Q473.Division.Section
import Q473.ModelBridge.GeneralAction

/-! # The geometric endomorphism action and Poincaré splitting -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

/-- The stabilizer is the kernel of the actual conjugation action. The
same kernel works for every simple CM source and every torsion prime. -/
theorem geometricInputs_of_endomorphisms
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (htorus : ∀ B : AbelianVariety (AlgebraicClosure K), SimpleCM B →
      ∃ j : AlgebraicClosure (AlgebraicClosure K) →+* ℂ,
        Nonempty (B.ComplexPoints j ≃+ (Fin (2 * B.dim) → Additive Circle)))
    {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (homology : ↥(geometricEndRing A) →+* Module.End ℤ M)
    (hinj : Function.Injective homology) (hdim : Module.finrank ℤ M = 2 * A.dim)
    (hsplit : PoincareSplitting A) (hdesc : StableCMImageModel A) :
    Nonempty (GeometricInputs A) := by
  obtain ⟨D, grp, top, sep, ρ, hρ, ⟨red, hred⟩, hact⟩ :=
    geometric_end_action A homology hinj hdim
  letI : Group D := grp
  letI : TopologicalSpace D := top
  letI : T1Space D := sep
  refine ⟨{ embedding := ι, torus := e, uniformisation := htorus, D := D,
            action := ρ, continuous := hρ, red := red, red_injective := hred,
            retraction := ?_, descent := cmImageDescent_of_stableCMImageModel A hdesc }⟩
  intro B f hB hrep hf
  obtain ⟨n, r, hn, hr, hfr⟩ := hsplit.retract B f hB hrep hf
  exact ⟨n, r, hn, hr, hact ⟨f.comp r, hfr⟩⟩

end Q473.Division
