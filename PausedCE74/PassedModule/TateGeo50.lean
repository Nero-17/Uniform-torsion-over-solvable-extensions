import TateGeo41
import TateGeo47

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem zarhin_product50 {p g d : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    (i : Member g d) (D : AbelianVariety i.K) (dim : D.dim = i.variety.dim)
    (P : BinaryProduct i.variety D) (W : FinitePower P.variety 4) :
    ∃ w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate W.variety p,
      ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i D dim) s).val *ᵥ x) =
        primaryGaloisRep W.variety p s (w x) :=
  zarhin_point_equiv47 (p := p) analytic i D W.variety dim
    (geo40Product P W) (geo41Product P W)

end Q473Plus
