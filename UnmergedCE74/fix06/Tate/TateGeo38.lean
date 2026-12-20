import TateGeo22
import TateGeo26
import Q473Plus.ZarhinImage

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473Plus.Cad.LevelThree

variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient38" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

/-- The same partner lattice occurs in all four copies and in the
restriction comparison with the residue-field representation. -/
theorem integralTypes_of_partner_fibres38
    (analytic : GeometricUniformisation)
    (B : ∀ i : Member g d, AbelianVariety i.K)
    (dim : ∀ i, (B i).dim = i.variety.dim)
    (S : Set (Subgroup Ambient38)) (fin : S.Finite)
    (fibres : ∀ i : Member g d,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Ambient38,
          Continuous ρ ∧ ρ.range ∈ S ∧
          ∃ (e : i.K ≃+* E) (a : Ambient38),
            ∀ u : Gal i.K,
              a * zarhinRep analytic i (partnerTateRep22 analytic p i (B i) (dim i)) u =
                ρ (restriction26 E (gal20 e u)).val * a) :
    IntegralTypes g d p := by
  apply integralTypes_of_zarhin analytic
    (fun i => partnerTateRep22 analytic p i (B i) (dim i))
  exact residueSpecializedImages26
    (fun i : Member g d =>
      zarhinRep analytic i (partnerTateRep22 analytic p i (B i) (dim i))) S fin fibres

end Q473Plus
