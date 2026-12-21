import TateGeo27
import TateGeo44
import Q473Plus.GeometricIntegralImages
import Q473Plus.ResiduePointBase

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

theorem pullback_action85 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety) (bij : Function.Bijective f.pts) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      ∀ s : Gal L, ∀ y, b (primaryGaloisRep W p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y := by
  let u := (AddEquiv.ofBijective f.pts bij).trans (residuePointEquiv D)
  let v := geo44Tower W A u p
  let coord := zarhinCoordinates analytic p A dim
  refine ⟨v.trans (geometricBasis27 A coord), ?_⟩
  intro s y
  let t : Gal K := residueRestriction K L s
  have hu (x : W.Points) : u (s • x) = t • u x := by
    change residuePointEquiv D (f.pts (s • x)) = t • residuePointEquiv D (f.pts x)
    rw [f.equivariant, residuePointEquiv_smul]
  symm
  exact tateCoord_action coord t (forgetPrimary27 A (v y))
    (forgetPrimary27 A (v (primaryGaloisRep W p s y)))
    (fun n => (hu (y.val n).val).symm)

end Q473Plus
