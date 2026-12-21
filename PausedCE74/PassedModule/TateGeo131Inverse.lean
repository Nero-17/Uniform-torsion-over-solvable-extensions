import TateGeo130

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (D : PullbackModel A (residueSpecMap K L))
    (W : AbelianVariety L) (f : GroundMap W D.variety)
    (iso : ∀ T, Function.Bijective (f.app T))

noncomputable def pullbackGroundInverse131 : GroundMap D.variety W where
  app T := (AddEquiv.ofBijective (f.app T) (iso T)).symm.toAddMonoidHom
  natural := by
    intro S T v y
    apply (iso S).injective
    rw [f.natural]
    exact ((AddEquiv.ofBijective (f.app S) (iso S)).apply_symm_apply _).trans
      (congrArg (D.variety.restrict v)
        ((AddEquiv.ofBijective (f.app T) (iso T)).apply_symm_apply y)).symm

theorem pullbackGroundIdentities131 :
    (∀ T x, (pullbackGroundInverse131 D W f iso).app T (f.app T x) = x) ∧
    (∀ T y, f.app T ((pullbackGroundInverse131 D W f iso).app T y) = y) := by
  constructor
  · intro T x
    exact (AddEquiv.ofBijective (f.app T) (iso T)).symm_apply_apply x
  · intro T y
    exact (AddEquiv.ofBijective (f.app T) (iso T)).apply_symm_apply y

theorem pullbackSectionAction131 {g p : ℕ} [Fact p.Prime]
    (analytic : GeometricUniformisation) (dim : A.dim = 8*g)
    (isomorphism : ∀ T, Function.Bijective (f.app T)) :
    ∃ b : geometricTate W p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]),
      ∀ s : Gal L, ∀ y, b (primaryGaloisRep W p s y) =
        (zarhinAction analytic p A dim (residueRestriction K L s)).val *ᵥ b y := by
  obtain ⟨hl, hr⟩ := pullbackGroundIdentities131 D W f isomorphism
  exact pullback_iso_action130 analytic A dim D W f
    (pullbackGroundInverse131 D W f isomorphism)
    (hl (geometricSpec L)) (hr (geometricSpec L))

end Q473Plus
