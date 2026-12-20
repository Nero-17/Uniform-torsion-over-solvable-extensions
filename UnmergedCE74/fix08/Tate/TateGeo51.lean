import TateGeo50

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Matrix

theorem zarhin_product51 {p g d : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (products : ProductGeometry) (i : Member g d) (D : AbelianVariety i.K)
    (dim : D.dim = i.variety.dim) :
    ∃ (P : BinaryProduct i.variety D) (W : FinitePower P.variety 4)
      (w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate W.variety p),
      ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i D dim) s).val *ᵥ x) =
        primaryGaloisRep W.variety p s (w x) := by
  obtain ⟨P⟩ := products.prod i.variety D
  obtain ⟨W⟩ := products.power P.variety 4 (by decide)
  exact ⟨P, W, zarhin_product50 (p := p) analytic i D dim P W⟩

end Q473Plus
