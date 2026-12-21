import TateGeo8

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Matrix

variable {g d : ℕ}

/-- Use the geometric points of the supplied equal-dimensional variety.
The rank identification happens before choosing integral coordinates. -/
noncomputable def partnerCoordinates22 (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (B : AbelianVariety i.K)
    (dim : B.dim = i.variety.dim) :
    LayerCoordinates p (Fin (2*g)) B.Points := by
  apply Classical.choice
  obtain ⟨ι, e, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 i.K).1 B
  exact nonempty_layer_coordinates B ι e p _ (by rw [Fintype.card_fin, dim, i.dimension])

noncomputable def partnerTateRep22 (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (B : AbelianVariety i.K)
    (dim : B.dim = i.variety.dim) :
    Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p] :=
  LayerCoordinates.representation (Gal i.K) (partnerCoordinates22 analytic p i B dim)

theorem zarhin_partner_four22 (analytic : GeometricUniformisation)
    (p : ℕ) [Fact p.Prime] (i : Member g d) (B : AbelianVariety i.K)
    (dim : B.dim = i.variety.dim)
    (s : Gal i.K) (x : FourPairs (Fin (2*g)) → ℤ_[p]) (j : Fin 4) :
    fourCoordinates8
      ((zarhinRep analytic i (partnerTateRep22 analytic p i B dim) s).val *ᵥ x) j =
      ((tateRep analytic p i s).val *ᵥ (fourCoordinates8 x j).1,
       (LayerCoordinates.representation (Gal i.K)
         (partnerCoordinates22 analytic p i B dim) s).val *ᵥ (fourCoordinates8 x j).2) :=
  zarhin_four_equivariant8 analytic i (partnerTateRep22 analytic p i B dim) s x j

end Q473Plus
