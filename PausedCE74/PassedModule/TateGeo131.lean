import TateGeo85

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem pullback_inverse131 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety) (bij : Function.Bijective f.pts) :
    ∃ b : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate W p,
      ∀ s : Gal L, ∀ x,
        b ((zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ x) =
          primaryGaloisRep W p s (b x) := by
  obtain ⟨b, hb⟩ := pullback_action85 (p := p) analytic A dim D W f bij
  refine ⟨b.symm, ?_⟩
  intro s x
  apply b.injective
  rw [LinearEquiv.apply_symm_apply, hb, LinearEquiv.apply_symm_apply]

end Q473Plus
