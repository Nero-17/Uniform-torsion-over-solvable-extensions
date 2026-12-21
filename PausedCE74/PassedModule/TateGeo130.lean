import TateGeo85
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem pullback_iso_action130 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety) (inv : GroundMap D.variety W)
    (left : ∀ x, inv.pts (f.pts x) = x) (right : ∀ y, f.pts (inv.pts y) = y) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      ∀ s : Gal L, ∀ y, b (primaryGaloisRep W p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y := by
  have hleft : Function.LeftInverse inv.pts f.pts := left
  have hright : Function.RightInverse inv.pts f.pts := right
  exact pullback_action85 analytic A dim D W f ⟨hleft.injective, hright.surjective⟩

end Q473Plus
