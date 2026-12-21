import TateGeo85

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem pullback_orbit132 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety) (bij : Function.Bijective f.pts) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      Set.range (fun s : Gal L => fun v => b (primaryGaloisRep W p s (b.symm v))) =
        (fun t : Gal K => fun v : FourPairs (Fin (2*g)) → ℤ_[p] =>
          (zarhinAction analytic p A dim t).val *ᵥ v) '' Set.range (residueRestriction K L) := by
  obtain ⟨b, hb⟩ := pullback_action85 (p := p) analytic A dim D W f bij
  refine ⟨b, ?_⟩
  have ht (s : Gal L) :
      (fun v => b (primaryGaloisRep W p s (b.symm v))) =
      (fun v => (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ v) := by
    funext v
    rw [hb, b.apply_symm_apply]
  ext u
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨residueRestriction K L s, ⟨s, rfl⟩, (ht s).symm⟩
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, ht s⟩

end Q473Plus
