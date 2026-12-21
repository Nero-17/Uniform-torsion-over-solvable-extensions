import TateGeo85

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem pullback_inverse132 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety) (j : GroundMap D.variety W)
    (left : Function.LeftInverse j.pts f.pts) (right : Function.RightInverse j.pts f.pts) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      (∀ s : Gal L, ∀ y, b (primaryGaloisRep W p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y) ∧
      ∀ s : Gal L, ∀ v, b.symm
        ((zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ v) =
        primaryGaloisRep W p s (b.symm v) := by
  obtain ⟨b, hb⟩ := pullback_action85 (p := p) analytic A dim D W f
    ⟨left.injective, right.surjective⟩
  refine ⟨b, hb, ?_⟩
  intro s v
  apply b.injective
  rw [b.apply_symm_apply, hb, b.apply_symm_apply]

end Q473Plus
