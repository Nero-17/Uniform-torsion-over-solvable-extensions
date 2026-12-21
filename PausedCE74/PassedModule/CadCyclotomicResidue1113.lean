import CadCoordinateResidue1113
import CadResidueCoefficients1113

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open MvPolynomial

set_option maxHeartbeats 1600000 in
theorem cyclotomic_residue1113 {g d N : ℕ} (i : Member g d)
    {k : Type} [Field k] [NumberField k] (ζ : k) (_prim : IsPrimitiveRoot ζ N)
    {A : Type} [CommRing A] [Algebra ℚ A] (coeff : k →ₐ[ℚ] A)
    {ι : Type} (c : ι → A)
    (gen : Algebra.adjoin ℚ (Set.range (fun t : Option ι => t.elim (coeff ζ) c)) = ⊤)
    (v : A →ₐ[ℚ] i.K) :
    evaluationResidue1113 v =
      IntermediateField.adjoin ℚ (Set.range (fun t : Option ι => v (t.elim (coeff ζ) c))) ∧
    ∃ j : k →ₐ[ℚ] evaluationResidue1113 v,
      Function.Injective j ∧ (∀ a, (j a : i.K) = v (coeff a)) ∧
      Module.finrank ℚ k ≤ Module.finrank ℚ (evaluationResidue1113 v) ∧
      Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
      Module.finrank (evaluationResidue1113 v) i.K ≤ d := by
  let y : Option ι → A := fun t => t.elim (coeff ζ) c
  have ev : v.comp (aeval (R := ℚ) y) = aeval (R := ℚ) (fun t => v (y t)) := by
    apply MvPolynomial.algHom_ext
    intro t
    simp
  change Algebra.adjoin ℚ (Set.range y) = ⊤ at gen
  rw [Algebra.adjoin_range_eq_range_aeval] at gen
  obtain ⟨j, inj, hj, _, lo, hi, rel⟩ := residue_coefficients1113 i coeff v
  refine ⟨?_, j, inj, hj, lo, hi, rel⟩
  rw [← coordinate_residue1113]
  change evaluationResidue1113 v = evaluationResidue1113 (aeval (R := ℚ) (fun t => v (y t)))
  rw [← ev]
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    have ha : a ∈ (aeval (R := ℚ) y).range := by rw [gen]; trivial
    obtain ⟨p, rfl⟩ := ha
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨aeval (R := ℚ) y p, rfl⟩

end Q473Plus.Cad
